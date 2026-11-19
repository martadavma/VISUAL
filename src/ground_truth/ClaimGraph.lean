/-
  ClaimGraph.lean — extract a claim graph (JSON IR v0.1) from a Lean 4 proof.

  Usage (in any file that imports this module):
    #claim_graph foo                 -- prints the JSON as an info message
    #claim_graph foo "out/foo.json"  -- writes the JSON to a file

  Strategy: walk the *elaborated proof term* of the declaration.
    * `have` / `letFun`  -> `have` node
    * `T.casesOn ...`    -> `case_split` node + one `case` node per constructor
    * everything else    -> only contributes `uses` edges (free variables that
                            are hypotheses/haves/cases, and cited theorems)
  See the policy notes at the top of each section.
-/
import Lean

open Lean Meta Elab Command

namespace ClaimGraph

/-! ## Internal graph representation -/

structure Node where
  key : Nat                      -- creation index (temporary id)
  rank : Nat                     -- 0 top-level hyp, 1 lemma, 2 step, 3 goal
  kind : String
  text : String
  lean : Option Json := none
  scope : Option Nat := none     -- key of the enclosing `case` node
  justification : Option Json := none

structure Edge where
  src : Nat
  dst : Nat
  kind : String
  deriving BEq

structure State where
  nodes : Array Node := #[]
  edges : Array Edge := #[]
  fvarNode : Std.HashMap FVarId Nat := {}
  lemmaNode : Std.HashMap Name Nat := {}

abbrev M := StateT State MetaM

instance : Inhabited (M α) := ⟨throwError "unreachable"⟩

/-! ## Small helpers -/

def obj (kvs : List (String × String)) : Json :=
  Json.mkObj (kvs.map fun (k, v) => (k, Json.str v))

/-- Pretty-print on a single (very wide) line. -/
def fmt (e : Expr) : MetaM String := do
  return Std.Format.pretty (← ppExpr e) 1000000

def addNode (rank : Nat) (kind text : String) (lean : Option Json := none)
    (scope : Option Nat := none) (justification : Option Json := none) : M Nat := do
  let s ← get
  let k := s.nodes.size
  set { s with nodes := s.nodes.push { key := k, rank, kind, text, lean, scope, justification } }
  return k

def addEdge (src dst : Nat) (kind : String) : M Unit := do
  if src == dst then return
  let e : Edge := { src, dst, kind }
  modify fun s => if s.edges.contains e then s else { s with edges := s.edges.push e }

/-! ## Citation policy
A constant is "cited" (becomes a `lemma` node) iff it is a theorem or axiom.
Definitions, instances, constructors, recursors are never cited.
TODO: make sure this account for all Lean possibilitites -/

def isCitable (n : Name) : MetaM Bool := do
  match (← getEnv).find? n with
  | some (.thmInfo _) => return true
  | some (.axiomInfo _) => return true
  | _ => return false

def lemmaKey (n : Name) : M Nat := do
  if let some k := (← get).lemmaNode[n]? then return k
  let info ← getConstInfo n
  let k ← addNode 1 "lemma" (← fmt info.type) (some (obj [("name", n.toString)]))
  modify fun s => { s with lemmaNode := s.lemmaNode.insert n k }
  return k

/-! ## Dependencies of a term -/

/-- Free variables and constants of `e`, in left-to-right order of first occurrence. -/
partial def collectRefs (e : Expr) (seen : Std.HashSet Expr) (acc : Array (Sum FVarId Name)) :
    Std.HashSet Expr × Array (Sum FVarId Name) :=
  if seen.contains e then (seen, acc) else
  let seen := seen.insert e
  match e with
  | .fvar id => (seen, acc.push (.inl id))
  | .const n _ => (seen, acc.push (.inr n))
  | .app f a =>
    let (s, ac) := collectRefs f seen acc
    collectRefs a s ac
  | .lam _ t b _ | .forallE _ t b _ =>
    let (s, ac) := collectRefs t seen acc
    collectRefs b s ac
  | .letE _ t v b _ =>
    let (s, ac) := collectRefs t seen acc
    let (s, ac) := collectRefs v s ac
    collectRefs b s ac
  | .mdata _ b | .proj _ _ b => collectRefs b seen acc
  | _ => (seen, acc)

/-- Add `uses` edges from `owner` to every step/hypothesis/lemma mentioned in `e`. -/
def useRefs (owner : Nat) (e : Expr) : M Unit := do
  let (_, rs) := collectRefs e {} #[]
  for r in rs do
    match r with
    | .inl id =>
      if let some k := (← get).fvarNode[id]? then addEdge owner k "uses"
    | .inr n =>
      if ← isCitable n then
        let k ← lemmaKey n
        addEdge owner k "uses"

/-! ## Justification of a node

`term` unless the root of the proof is a case split, in which case
`{"kind":"tactic","name":"cases"}`. (Looks through `have`s.) -/

partial def rootIsCases (e : Expr) : MetaM Bool := do
  match e with
  | .mdata _ b => rootIsCases b
  | .letE _ _ _ b _ => rootIsCases b
  | _ =>
    if e.isAppOfArity ``letFun 4 then
      match e.getArg! 3 with
      | .lam _ _ b _ => rootIsCases b
      | _ => return false
    else
      let fn := e.getAppFn
      return fn.isConst && isCasesOnRecursor (← getEnv) fn.constName!

def justOf (e : Expr) : MetaM Json := do
  if ← rootIsCases e then
    return obj [("kind", "tactic"), ("name", "cases")]
  else
    return obj [("kind", "term")]

/-! ## The walk
    Walk though the body until goal is reached -/

mutual

partial def walk (owner : Nat) (e : Expr) : M Unit := do
  match e with
  | .mdata _ b => walk owner b
  | .letE n t v b _ => walkLet owner n t v b
  | _ =>
    if e.isAppOfArity ``letFun 4 then
      match e.getArg! 3 with
      | .lam n t b _ => walkLet owner n t (e.getArg! 2) b
      | _ => useRefs owner e
    else
      let fn := e.getAppFn
      if fn.isConst && isCasesOnRecursor (← getEnv) fn.constName! then
        walkCases owner e
      else
        useRefs owner e

/-- `have n : t := v; b`. Propositions become `have` nodes; data `let`s are transparent. -/
partial def walkLet (owner : Nat) (n : Name) (t v b : Expr) : M Unit := do
  if ← isProp t then
    withLocalDeclD n t fun x => do
      let k ← addNode 2 "have" s!"{← fmt x} : {← fmt t}" none none (some (← justOf v))
      modify fun s => { s with fvarNode := s.fvarNode.insert x.fvarId! k }
      walk k v
      walk owner (b.instantiate1 x)
  else
    useRefs owner v
    withLetDecl n t v fun x => walk owner (b.instantiate1 x)

/-- `I.casesOn params motive indices major minors... extra...` -/
partial def walkCases (owner : Nat) (e : Expr) : M Unit := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let ind ← getConstInfoInduct fn.constName!.getPrefix
  let majorIdx := ind.numParams + 1 + ind.numIndices
  let nCtors := ind.ctors.length
  if args.size < majorIdx + 1 + nCtors then
    useRefs owner e
    return
  let major := args[majorIdx]!
  let majorTy ← inferType major
  let majorTyW ← whnf majorTy
  let split ← addNode 2 "case_split" (← fmt majorTy)
    (some (obj [("tactic", "cases"), ("scrutinee", ← fmt major)]))
  addEdge owner split "uses"
  useRefs split major
  let lvls := majorTyW.getAppFn.constLevels!
  let params := majorTyW.getAppArgs.extract 0 ind.numParams
  -- `cases` generalizes the scrutinee: the motive is `fun t => h = t → goal`, every
  -- minor premise takes an extra equation binder, and the call is applied to `Eq.refl h`.
  -- These `extra` arguments are bookkeeping, not mathematical content.
  let extra := args.extract (majorIdx + 1 + nCtors) args.size
  for i in [:nCtors] do
    walkMinor split ind.ctors[i]! lvls params extra.size args[majorIdx + 1 + i]!
  for a in extra do
    let h := a.getAppFn
    unless h.isConstOf ``Eq.refl || h.isConstOf ``HEq.refl do
      useRefs owner a

partial def walkMinor (split : Nat) (ctor : Name) (lvls : List Level) (params : Array Expr)
    (nExtra : Nat) (minor : Expr) : M Unit := do
  let ci ← getConstInfoCtor ctor
  let nf := ci.numFields
  lambdaBoundedTelescope minor nf fun xs body => do
    if xs.size == nf then
      walkBranch split ctor lvls params nExtra xs body
    else
      -- the minor premise is not syntactically a lambda: open its type instead
      forallBoundedTelescope (← inferType minor) (some nf) fun ys _ => do
        walkBranch split ctor lvls params nExtra ys (mkAppN minor ys)

/-- One `case` node. Text policy: a single propositional field -> its type
    (e.g. `p` for `Or.inl hp`); otherwise the constructor pattern. -/
partial def walkBranch (split : Nat) (ctor : Name) (lvls : List Level) (params : Array Expr)
    (nExtra : Nat) (xs : Array Expr) (body : Expr) : M Unit :=
  -- peel the bookkeeping equation binders (see `walkCases`)
  lambdaBoundedTelescope body nExtra fun _ body => do
  let mut propFields : Array Expr := #[]
  for x in xs do
    if ← isProp (← inferType x) then propFields := propFields.push x
  let text ←
    if xs.size == 1 && propFields.size == 1 then fmt (← inferType xs[0]!)
    else fmt (mkAppN (mkConst ctor lvls) (params ++ xs))
  let k ← addNode 2 "case" text (some (obj [("ctor", ctor.toString)])) none (some (← justOf body))
  addEdge k split "case_of"
  for x in propFields do
    let h ← addNode 2 "hypothesis" s!"{← fmt x} : {← fmt (← inferType x)}" none (some k)
    modify fun s => { s with fvarNode := s.fvarNode.insert x.fvarId! h }
  walk k body

end

/-! ## Finalization: ordering, ids, JSON -/

def nodeJson (idx : Std.HashMap Nat Nat) (n : Node) (i : Nat) : Json :=
  let base : List (String × Json) :=
    [("id", Json.str s!"n{i}"), ("kind", Json.str n.kind), ("text", Json.str n.text)]
  let l := match n.lean with | some j => [("lean", j)] | none => []
  let sc := match n.scope with
    | some k => [("scope", Json.str s!"n{idx.getD k 0}")] | none => []
  let j := match n.justification with | some j => [("justification", j)] | none => []
  Json.mkObj (base ++ l ++ sc ++ j)

/- Sort the inputs into "data", "claim/hypothesis" and "goal".
    Loops through term's inputs and classifies as:
        1. Input is a number. It is not a claim, so it goes into context list.
        2. Input is a hypothesis.
      TODO: finish this list
    Create goal node here, since edges need to be able to reach it,
    but will be added last. -/
def extract (declName : Name) : MetaM Json := do
  let info ← getConstInfo declName
  let some value := info.value? | throwError "{declName} has no proof term (axiom/opaque?)"
  let (ctxEntries, st) ← lambdaTelescope value fun xs body => (do
    let mut ctxEntries : Array Json := #[]
    for x in xs do
      let ty ← inferType x
      let nm ← fmt x
      if ← isProp ty then
        let k ← addNode 0 "hypothesis" s!"{nm} : {← fmt ty}"
        modify fun s => { s with fvarNode := s.fvarNode.insert x.fvarId! k }
      else
        ctxEntries := ctxEntries.push (obj [("name", nm), ("type", ← fmt ty)])
    let goal ← addNode 3 "goal" (← fmt (← inferType body)) none none (some (← justOf body))
    walk goal body
    return ctxEntries : M (Array Json)).run {}
  -- deterministic order: (rank, creation index)
  let sorted := st.nodes.qsort fun a b => a.rank < b.rank || (a.rank == b.rank && a.key < b.key)
  let mut idx : Std.HashMap Nat Nat := {}
  for h : i in [:sorted.size] do
    idx := idx.insert sorted[i].key i
  let nodes := (sorted.mapIdx fun i n => nodeJson idx n i)
  let edges := st.edges.map fun e => (idx.getD e.src 0, idx.getD e.dst 0, e.kind)
  let edges := edges.qsort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let edgeJson := edges.map fun (s, d, k) =>
    Json.mkObj [("src", Json.str s!"n{s}"), ("dst", Json.str s!"n{d}"), ("kind", Json.str k)]
  return Json.mkObj [
    ("ir_version", Json.str "0.1"),
    ("source", obj [("producer", "lean-extractor"), ("declaration", declName.toString)]),
    ("context", Json.arr ctxEntries),
    ("nodes", Json.arr nodes),
    ("edges", Json.arr edgeJson)]

/-! ## Command: to call #claim_graph and to indicate how to use the tool
                1. Find the theorem
                2. Call the main function, extract, on it. This returns the JSON.
                3. Write the JSON to build/foo.json. -/

syntax (name := claimGraphCmd) "#claim_graph " ident (str)? : command

@[command_elab claimGraphCmd] def elabClaimGraph : CommandElab := fun stx => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let json ← liftTermElabM (extract declName)
  match stx[2].getOptional? with
  | some p =>
    let path : System.FilePath := ⟨p.isStrLit?.getD ""⟩
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path (json.pretty ++ "\n")
  | none => logInfo json.pretty

end ClaimGraph
