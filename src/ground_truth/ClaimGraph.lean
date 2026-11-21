/-
  ClaimGraph.lean — extract a claim graph (JSON IR v0.2) from a Lean 4 proof.

  Usage (in any file that imports this module):
    #claim_graph foo                  -- prints the JSON as an info message
    #claim_graph foo "out/foo.json"   -- writes the JSON to a file

  Strategy: walk the *elaborated proof term* of the declaration.
    * `have` / `letFun`           -> `have` node
    * `T.casesOn`, `T.rec`, ...   -> `case_split` node + one `case` node per constructor
    * an application `f a b`      -> edges from the current node: `f` is the `rule`,
                                     the claims inside the explicit arguments are `premise`s
  Edges point from a conclusion to what it relies on (see schema/claim_graph.schema.json).
  The output has one node / edge / context entry per line.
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
  lean : Option String := none           -- already-rendered JSON object
  scope : Option Nat := none             -- key of the enclosing `case` node
  justification : Option String := none  -- already-rendered JSON object

structure Edge where
  src : Nat
  dst : Nat
  kind : String                  -- uses | case_of | closes
  role : Option String := none   -- rule | premise | scrutinee   (uses edges only)
  arg : Option Nat := none       -- premise: position among the rule's explicit arguments
  ofRule : Option Nat := none    -- premise: key of the rule node it is an input to
  deriving BEq

structure State where
  nodes : Array Node := #[]
  edges : Array Edge := #[]
  fvarNode : Std.HashMap FVarId Nat := {}
  lemmaNode : Std.HashMap Name Nat := {}
  /-- binders introduced by `cases`/`induction` generalization (equations); never claims -/
  bookkeep : Std.HashSet FVarId := {}
  /-- the `case` node currently being walked, if any -/
  curScope : Option Nat := none

abbrev M := StateT State MetaM

instance : Inhabited (M α) := ⟨throwError "unreachable"⟩

/-! ## Small helpers -/

def q (s : String) : String := (Json.str s).compress

/-- Render a one-line JSON object whose values are already rendered. -/
def objR (kvs : List (String × String)) : String :=
  "{" ++ ", ".intercalate (kvs.map fun (k, v) => s!"{q k}: {v}") ++ "}"

/-- Render a one-line JSON object with string values. -/
def objS (kvs : List (String × String)) : String :=
  objR (kvs.map fun (k, v) => (k, q v))

/-- Pretty-print on a single (very wide) line. -/
def fmt (e : Expr) : MetaM String := do
  return Std.Format.pretty (← ppExpr e) 1000000

/-- Like `fmt`, but also prints proof terms (needed for constructor patterns). -/
def fmtProofs (e : Expr) : MetaM String :=
  withTheReader Core.Context (fun c => { c with options := c.options.setBool `pp.proofs true }) (fmt e)

def addNode (rank : Nat) (kind text : String) (lean : Option String := none)
    (scope : Option Nat := none) (justification : Option String := none) : M Nat := do
  let s ← get
  let k := s.nodes.size
  set { s with nodes := s.nodes.push { key := k, rank, kind, text, lean, scope, justification } }
  return k

def addEdge (src dst : Nat) (kind : String) (role : Option String := none)
    (arg : Option Nat := none) (ofRule : Option Nat := none) : M Unit := do
  if src == dst then return
  let e : Edge := { src, dst, kind, role, arg, ofRule }
  modify fun s => if s.edges.contains e then s else { s with edges := s.edges.push e }

/-! ## Lemma nodes

Citation policy.
* A constant is *cited as a plain dependency* (when merely mentioned inside an argument) iff it
  is a theorem or an axiom.
* A constant is the *rule* of a proof step (head of an application that is itself a proof) iff it
  is a theorem, an axiom, a constructor (`And.intro`, `Or.inl`, ...), or one of a few
  proof-combinators that are definitions (`absurd`, `False.elim`).
  Transport/bookkeeping definitions (`Eq.ndrec`, `Eq.mpr`, `cast`, ...) are never rules. -/

def isCitable (n : Name) : MetaM Bool := do
  match (← getEnv).find? n with
  | some (.thmInfo _) => return true
  | some (.axiomInfo _) => return true
  | _ => return false

def isRuleConst (n : Name) : MetaM Bool := do
  match (← getEnv).find? n with
  | some (.thmInfo _) => return true
  | some (.axiomInfo _) => return true
  | some (.ctorInfo _) => return true
  | _ => return n == ``absurd || n == ``False.elim

def lemmaKey (n : Name) : M Nat := do
  if let some k := (← get).lemmaNode[n]? then return k
  let info ← getConstInfo n
  let k ← addNode 1 "lemma" (← fmt info.type) (some (objS [("name", n.toString)]))
  modify fun s => { s with lemmaNode := s.lemmaNode.insert n k }
  return k

/-! ## References inside a term -/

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

def refTarget (r : Sum FVarId Name) : M (Option Nat) := do
  match r with
  | .inl id => return (← get).fvarNode[id]?
  | .inr n =>
    if ← isCitable n then
      let k ← lemmaKey n
      return some k
    else
      return none

/-- `uses` edges from `owner` to every claim (hypothesis, `have`, case, lemma) mentioned in `e`,
    all carrying the given label. -/
def refEdges (owner : Nat) (e : Expr) (role : Option String := none)
    (arg : Option Nat := none) (ofRule : Option Nat := none) : M Unit := do
  let (_, rs) := collectRefs e {} #[]
  for r in rs do
    if let some t ← refTarget r then
      addEdge owner t "uses" role arg ofRule

/-- For each argument of `fn args`, is it explicit? -/
def explicitFlags (fn : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  let mut ty ← inferType fn
  let mut flags : Array Bool := #[]
  for a in args do
    ty ← whnf ty
    match ty with
    | .forallE _ _ b bi =>
      flags := flags.push bi.isExplicit
      ty := b.instantiate1 a
    | _ => flags := flags.push true
  return flags

/-! ## Splits -/

structure SplitInfo where
  tac : String          -- "cases" | "induction"
  ind : Name            -- the inductive type being split
  majorIdx : Nat        -- position of the scrutinee among the arguments
  firstMinor : Nat      -- position of the first minor premise (one per constructor)
  extraStart : Nat      -- first argument after the minors / major (generalization extras)

/-- Recognize the eliminators that `cases` / `induction` produce. -/
def splitInfo? (n : Name) : MetaM (Option SplitInfo) := do
  let env ← getEnv
  let casesLike (ind : Name) : MetaM (Option SplitInfo) := do
    let some (.inductInfo iv) := env.find? ind | return none
    let mi := iv.numParams + 1 + iv.numIndices
    return some { tac := "cases", ind, majorIdx := mi, firstMinor := mi + 1,
                  extraStart := mi + 1 + iv.ctors.length }
  if isCasesOnRecursor env n then return (← casesLike n.getPrefix)
  if n.isStr && n.getString! == "casesAuxOn" then return (← casesLike n.getPrefix)
  -- `induction n` on a Nat uses the custom eliminator `Nat.recAux`
  if n == ``Nat.recAux then
    return some { tac := "induction", ind := ``Nat, majorIdx := 3, firstMinor := 1, extraStart := 4 }
  if n == ``Eq.rec || n == ``HEq.rec then return none
  if let some (.recInfo r) := env.find? n then
    if r.numMotives == 1 then
      let ind := n.getPrefix
      let some (.inductInfo iv) := env.find? ind | return none
      if r.numMinors != iv.ctors.length then return none
      let mi := r.numParams + r.numMotives + r.numMinors + r.numIndices
      return some { tac := "induction", ind, majorIdx := mi,
                    firstMinor := r.numParams + r.numMotives, extraStart := mi + 1 }
  return none

partial def rootSplit (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  match e with
  | .letE _ _ _ b _ => rootSplit b
  | _ =>
    if e.isAppOfArity ``letFun 4 then
      match e.getArg! 3 with
      | .lam _ _ b _ => rootSplit b
      | _ => return none
    else
      let fn := e.getAppFn
      if fn.isConst then return (← splitInfo? fn.constName!).map (·.tac) else return none

/-- `term`, unless the root of the proof is a split (looks through `have`s). -/
def justOf (e : Expr) : MetaM String := do
  match ← rootSplit e with
  | some t => return objS [("kind", "tactic"), ("name", t)]
  | none => return objS [("kind", "term")]

def isReflProof (e : Expr) : Bool :=
  let h := e.getAppFn
  h.isConstOf ``Eq.refl || h.isConstOf ``HEq.refl

/-- Number of recursive fields of a constructor (= number of induction hypotheses). -/
def recFieldCount (indName ctor : Name) : MetaM Nat := do
  let ci ← getConstInfoCtor ctor
  forallTelescopeReducing ci.type fun xs _ => do
    let mut n := 0
    for f in xs.extract ci.numParams xs.size do
      let isRec ← forallTelescopeReducing (← inferType f) fun _ b => pure (b.getAppFn.isConstOf indName)
      if isRec then n := n + 1
    return n

/-! ## The walk -/

mutual

/-- Walk the proof `e`; every claim it relies on is attached to `owner`. -/
partial def walk (owner : Nat) (e : Expr) : M Unit := do
  let e := e.consumeMData.headBeta
  match e with
  | .letE n t v b _ => walkLet owner n t v b
  | .lam .. =>
    -- `intro`: propositional binders become hypotheses, data binders are transparent
    lambdaTelescope e fun xs b => do
      for x in xs do
        let t ← inferType x
        if ← isProp t then
          let k ← addNode 2 "hypothesis" s!"{← fmt x} : {← fmt t}" none (← get).curScope
          modify fun s => { s with fvarNode := s.fvarNode.insert x.fvarId! k }
      walk owner b
  | _ =>
    if e.isAppOfArity ``letFun 4 then
      match e.getArg! 3 with
      | .lam n t b _ => walkLet owner n t (e.getArg! 2) b
      | _ => walkApp owner e
    else
      let fn := e.getAppFn
      let args := e.getAppArgs
      -- `cases`/`induction` generalize the scrutinee and transport with `Eq.ndrec`
      -- along an equation they themselves introduced: that is bookkeeping, look through it.
      if (fn.isConstOf ``Eq.ndrec || fn.isConstOf ``Eq.rec) && args.size ≥ 6 then
        let (_, rs) := collectRefs args[5]! {} #[]
        let bk := (← get).bookkeep
        let mut proofFVars : Array FVarId := #[]
        for r in rs do
          if let .inl id := r then
            if ← isProp (← id.getType) then proofFVars := proofFVars.push id
        if !proofFVars.isEmpty && proofFVars.all bk.contains then
          walk owner (mkAppN args[3]! (args.extract 6 args.size))
          return
      if fn.isConst then
        if let some si ← splitInfo? fn.constName! then
          walkSplit owner si e
          return
      walkApp owner e

/-- `have n : t := v; b`. Propositions become `have` nodes; data `let`s are transparent. -/
partial def walkLet (owner : Nat) (n : Name) (t v b : Expr) : M Unit := do
  if ← isProp t then
    withLocalDeclD n t fun x => do
      let k ← addNode 2 "have" s!"{← fmt x} : {← fmt t}" none none (some (← justOf v))
      modify fun s => { s with fvarNode := s.fvarNode.insert x.fvarId! k }
      walk k v
      walk owner (b.instantiate1 x)
  else
    refEdges owner v
    withLetDecl n t v fun x => walk owner (b.instantiate1 x)

/-- An ordinary proof step `f a₁ … aₙ`: `f` is the rule, the claims inside the explicit
    arguments are premises (input `i` = i-th explicit argument), claims inside implicit
    arguments are plain dependencies. -/
partial def walkApp (owner : Nat) (e : Expr) : M Unit := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.isEmpty then
    refEdges owner fn
    return
  let rule? : Option Nat ←
    match fn with
    | .fvar id => pure ((← get).fvarNode[id]?)
    | .const n _ =>
      if (← isRuleConst n) && (← isProof e) then
        let k ← lemmaKey n
        pure (some k)
      else pure none
    | _ => pure none
  match rule? with
  | some r => addEdge owner r "uses" (some "rule")
  | none => refEdges owner fn
  let flags ← explicitFlags fn args
  let mut pos := 0
  for i in [:args.size] do
    if flags[i]! then
      match rule? with
      | some r => refEdges owner args[i]! (some "premise") (some pos) (some r)
      | none => refEdges owner args[i]!
      pos := pos + 1
    else
      refEdges owner args[i]!

/-- `T.casesOn params motive indices major minors… extra…`
    or `T.rec params motive minors… indices major extra…`. -/
partial def walkSplit (owner : Nat) (si : SplitInfo) (e : Expr) : M Unit := do
  let args := e.getAppArgs
  let ind ← getConstInfoInduct si.ind
  let nCtors := ind.ctors.length
  let isInd := si.tac == "induction"
  if args.size < si.extraStart || args.size < si.firstMinor + nCtors then
    walkApp owner e
    return
  let major := args[si.majorIdx]!
  let majorTy ← inferType major
  let majorTyW ← whnf majorTy
  let split ← addNode 2 "case_split" (← fmt majorTy)
    (some (objS [("tactic", si.tac), ("scrutinee", ← fmt major)]))
  addEdge owner split "uses"
  refEdges split major (some "scrutinee")
  let lvls := majorTyW.getAppFn.constLevels!
  let params := majorTyW.getAppArgs.extract 0 ind.numParams
  -- Generalization leaves extra arguments after the split: `Eq.refl x` proofs are
  -- bookkeeping; anything else is a real hypothesis that every branch receives.
  let extra := args.extract si.extraStart args.size
  for i in [:nCtors] do
    let ctor := ind.ctors[i]!
    let nIH ← if isInd then recFieldCount ind.name ctor else pure 0
    let k ← walkMinor split ctor lvls params nIH extra args[si.firstMinor + i]!
    addEdge owner k "closes"

partial def walkMinor (split : Nat) (ctor : Name) (lvls : List Level) (params : Array Expr)
    (nIH : Nat) (extra : Array Expr) (minor : Expr) : M Nat := do
  let ci ← getConstInfoCtor ctor
  let nf := ci.numFields
  let total := nf + nIH
  lambdaBoundedTelescope minor total fun xs body => do
    if xs.size == total then
      walkBranch split ctor lvls params nf extra xs body
    else
      -- the minor premise is not syntactically a lambda: open its type instead
      forallBoundedTelescope (← inferType minor) (some total) fun ys _ => do
        walkBranch split ctor lvls params nf extra ys (mkAppN minor ys)

/-- Apply `body` to the extra arguments of the split (see `walkSplit`), then continue with `k`. -/
partial def peelExtras (extra : Array Expr) (i : Nat) (b : Expr) (k : Expr → M Nat) : M Nat := do
  if h : i < extra.size then
    let a := extra[i]
    match b with
    | .lam n t body bi =>
      if isReflProof a then
        withLocalDecl n bi t fun y => do
          modify fun s => { s with bookkeep := s.bookkeep.insert y.fvarId! }
          peelExtras extra (i + 1) (body.instantiate1 y) k
      else
        peelExtras extra (i + 1) (body.instantiate1 a) k
    | _ => peelExtras extra (i + 1) (mkApp b a) k
  else
    k b

/-- One `case` node. Text policy: a single propositional field -> its type
    (e.g. `p` for `Or.inl hp`); otherwise the constructor pattern.
    Returns the key of the case node. -/
partial def walkBranch (split : Nat) (ctor : Name) (lvls : List Level) (params : Array Expr)
    (nf : Nat) (extra : Array Expr) (xs : Array Expr) (body : Expr) : M Nat := do
  let mut propFields : Array Expr := #[]
  for x in xs do
    if ← isProp (← inferType x) then propFields := propFields.push x
  let fields := xs.extract 0 nf
  let single ←
    if nf == 1 then do
      let t ← inferType fields[0]!
      pure (← isProp t)
    else pure false
  let text ←
    if single then do fmt (← inferType fields[0]!)
    else fmtProofs (mkAppN (mkConst ctor lvls) (params ++ fields))
  peelExtras extra 0 body fun b => do
    let k ← addNode 2 "case" text (some (objS [("ctor", ctor.toString)])) none (some (← justOf b))
    addEdge k split "case_of"
    for x in propFields do
      let h ← addNode 2 "hypothesis" s!"{← fmt x} : {← fmt (← inferType x)}" none (some k)
      modify fun s => { s with fvarNode := s.fvarNode.insert x.fvarId! h }
    let saved := (← get).curScope
    modify fun s => { s with curScope := some k }
    walk k b
    modify fun s => { s with curScope := saved }
    return k

end

/-! ## Finalization: ordering, ids, JSON text (one node / edge per line) -/

def nodeLine (idx : Std.HashMap Nat Nat) (n : Node) (i : Nat) : String :=
  let base : List (String × String) :=
    [("id", q s!"n{i}"), ("kind", q n.kind), ("text", q n.text)]
  let l := match n.lean with | some j => [("lean", j)] | none => []
  let sc := match n.scope with
    | some k => [("scope", q s!"n{idx.getD k 0}")] | none => []
  let j := match n.justification with | some j => [("justification", j)] | none => []
  objR (base ++ l ++ sc ++ j)

def edgeLine (idx : Std.HashMap Nat Nat) (e : Edge) : String :=
  let base : List (String × String) :=
    [("src", q s!"n{idx.getD e.src 0}"), ("dst", q s!"n{idx.getD e.dst 0}"), ("kind", q e.kind)]
  let r := match e.role with | some r => [("role", q r)] | none => []
  let a := match e.arg with | some a => [("arg", toString a)] | none => []
  let o := match e.ofRule with | some k => [("of", q s!"n{idx.getD k 0}")] | none => []
  objR (base ++ r ++ a ++ o)

def arrR (items : List String) : String :=
  if items.isEmpty then "[]"
  else "[\n    " ++ ",\n    ".intercalate items ++ "\n  ]"

def extract (declName : Name) : MetaM String := do
  let info ← getConstInfo declName
  let some value := info.value? | throwError "{declName} has no proof term (axiom/opaque?)"
  let (ctxEntries, st) ← lambdaTelescope value fun xs body => (do
    let mut ctxEntries : Array String := #[]
    for x in xs do
      let ty ← inferType x
      let nm ← fmt x
      if ← isProp ty then
        let k ← addNode 0 "hypothesis" s!"{nm} : {← fmt ty}"
        modify fun s => { s with fvarNode := s.fvarNode.insert x.fvarId! k }
      else
        ctxEntries := ctxEntries.push (objS [("name", nm), ("type", ← fmt ty)])
    let goal ← addNode 3 "goal" (← fmt (← inferType body)) none none (some (← justOf body))
    walk goal body
    return ctxEntries : M (Array String)).run {}
  -- deterministic order: (rank, creation index)
  let sorted := st.nodes.qsort fun a b => a.rank < b.rank || (a.rank == b.rank && a.key < b.key)
  let mut idx : Std.HashMap Nat Nat := {}
  for h : i in [:sorted.size] do
    idx := idx.insert sorted[i].key i
  let nodes := (sorted.mapIdx fun i n => nodeLine idx n i).toList
  -- edges sorted by (source id, destination id, kind, arg)
  let key (e : Edge) : Nat × Nat × String × Nat :=
    (idx.getD e.src 0, idx.getD e.dst 0, e.kind, e.arg.getD 0)
  let edges := st.edges.qsort fun a b =>
    let (a1, a2, a3, a4) := key a
    let (b1, b2, b3, b4) := key b
    a1 < b1 || (a1 == b1 && (a2 < b2 || (a2 == b2 && (a3 < b3 || (a3 == b3 && a4 < b4)))))
  return "{\n" ++
    s!"  \"ir_version\": \"0.2\",\n" ++
    s!"  \"source\": {objS [("producer", "lean-extractor"), ("declaration", declName.toString)]},\n" ++
    s!"  \"context\": {arrR ctxEntries.toList},\n" ++
    s!"  \"nodes\": {arrR nodes},\n" ++
    s!"  \"edges\": {arrR (edges.map (edgeLine idx)).toList}\n" ++
    "}"

/-! ## Command -/

syntax (name := claimGraphCmd) "#claim_graph " ident (str)? : command

@[command_elab claimGraphCmd] def elabClaimGraph : CommandElab := fun stx => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let json ← liftTermElabM (extract declName)
  match stx[2].getOptional? with
  | some p =>
    let path : System.FilePath := ⟨p.isStrLit?.getD ""⟩
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path (json ++ "\n")
  | none => logInfo json

end ClaimGraph
