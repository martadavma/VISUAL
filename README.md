<html><head></head><body><h1>Trustworthy Lean Proofs Visualizations</h1>
<p><strong>Can you automatically verify that a generated visualization of a Lean proof is faithful to it, meaning it covers the proof, makes no unsound claims, and doesn't mislead?</strong></p>
<p>Lean gives you a ground truth that generic image-faithfulness benchmarks lack. This project uses it to check diagrams of proofs against the proofs themselves.</p>
<blockquote>
<p><strong>Status:</strong> early stage. Nothing here is implemented yet; this README describes the plan.</p>
</blockquote>
<h2>Motivation</h2>
<p>Current AI systems can produce good-looking, text-heavy diagrams explaining a proof. Nothing guarantees that the diagram is right. It may omit steps, state things the proof does not say, or suggest dependencies that do not exist. Existing benchmarks for technical image generation rely on hand-written scripts or rubrics. A formal proof can serve as a machine-checkable reference instead.</p>
<h2>Idea</h2>
<ol>
<li><strong>Extract ground truth.</strong> Turn a Lean proof into a canonical <em>claim graph</em>: hypotheses, lemmas used, <code>have</code> steps, case splits, and the goal, connected by dependency edges.</li>
<li><strong>Parse the visualization.</strong> Read the same kind of claim graph out of a generated diagram.</li>
<li><strong>Match and score.</strong> Align the diagram's claims with the ground truth, using Lean itself to check that matched statements are equivalent.</li>
<li><strong>Test the verifier.</strong> Seed errors (swapped hypotheses, flipped implications, dropped lemmas) and measure how often the verifier catches them, compared with an LLM-judge baseline.</li>
</ol>
<h2>Metrics</h2>

Metric | Question it answers
-- | --
Coverage | How much of the proof's claims and dependencies appear in the diagram?
Soundness | Does every claim shown in the diagram follow from the proof?
Round-trip | Do claims extracted from the diagram elaborate in Lean and match the original statements?
Not misleading (planned) | Does the diagram lead readers to false inferences even when every claim is true, for example through arrows, grouping, or omitted hypotheses?


<h2>Roadmap</h2>
<ul>
<li>[ ] Define the claim-graph format (JSON)</li>
<li>[ ] Lean-to-claim-graph extractor (dependency level, then step level)</li>
<li>[ ] Image-to-claim-graph parser</li>
<li>[ ] Matcher with Lean-based equivalence checks</li>
<li>[ ] Coverage, soundness, and round-trip metrics</li>
<li>[ ] Seeded-error benchmark and LLM-judge baseline</li>
<li>[ ] Larger proofs and decomposition</li>
<li>[ ] Human study on whether the visualizations help readers</li>
</ul>
<h2>Requirements</h2>
<p>TODO. Probably Lean 4 with Mathlib.</p>
