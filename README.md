# Logarithmic Proof-Labeling for K₅-Minor-Free Graphs

Contributors: **Iliya Ravesh** (corresponding contributor) and **[Ali Tavakoli](https://github.com/Alii-Tavakolii)**.

This project proves that a single deterministic one-round verifier can certify that a finite simple graph has no K₅ minor. With unique, polynomially bounded vertex identifiers, every K₅-minor-free graph admits accepting certificates of `O(log(n + 1))` bits per vertex. If the graph contains a K₅ minor, at least one vertex rejects for every assignment of finite certificates. The formal statement also covers disconnected and empty graphs.

The result answers Question 26 of Bousquet, Feuilloley, and Pierron at OPODIS 2021. The Lean theorem formalizes the upper bound. The manuscript obtains asymptotic optimality by combining that bound with the published lower bound.

- [Manuscript (PDF)](K5_Proof_Labeling_Lean_Verified.pdf) and [LaTeX source](Manuscript.tex)
- [Formal statement](MainTarget.lean) and [closed Lean theorem](external-wagner/UnifiedK5.lean), named `K5Audit.Local.logarithmicK5PLS`
- [Unified build transcript](external-wagner/lean-unified-build.log)

## Verify the proof

Install Bash, Git, Python 3, and [Elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
bash external-wagner/check.sh --unified
```

The script uses Lean **4.35.0-rc3** and a pinned mathlib revision. It checks out Juan Pablo Traverso Gianini’s formalization of Wagner’s structure theorem at commit `5b262124ae6c99661cf1e75bd0351cc7faab80c5`. The build requires network access to fetch the pinned dependencies.

The archived build compiled 148 modules. The script checks that the final theorem depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Nanoda 0.4.17 independently checked the exported theorem and its dependencies, totaling 17,090 declarations, without errors.

The historical build with `lake build K5AuditProofs` and Lean 4.19.0 covers the earlier verifier development. Use the unified command above to check the final theorem. The optional finite checks, `python3 check_finite.py`, require NetworkX.

## Proof map

| Step | Main files |
| --- | --- |
| Wagner decomposition, component splitting, and bag replacement | [WagnerObstructionSource](external-wagner/WagnerObstructionSource.lean), [WagnerInput](WagnerInput.lean), [ChordReplacement](ChordReplacement.lean), [RepairIteration](RepairIteration.lean) |
| Gluing planar torsos | [TriangleCoreGlue](TriangleCoreGlue.lean), [TriangleFacial](external-wagner/TriangleFacial.lean), [FacialTriangleGlue](external-wagner/FacialTriangleGlue.lean), [TriangleClosure](external-wagner/TriangleClosure.lean) |
| Spanning tree, edge ordering, and noncrossing | [ContourSpanningTree](external-wagner/ContourSpanningTree.lean), [ContourLinearization](external-wagner/ContourLinearization.lean), [ContourProjection](external-wagner/ContourProjection.lean) |
| Closed traversal, child ordering, and placement in the drawing | [ContourTransitions](external-wagner/ContourTransitions.lean), [EulerTreeCut](external-wagner/EulerTreeCut.lean), [EulerTreeIntervals](external-wagner/EulerTreeIntervals.lean), [ContourExtraction](external-wagner/ContourExtraction.lean) |
| Short certificates and verifier correctness | [PlanarFromDrawing](PlanarFromDrawing.lean), [RotationDegree](external-wagner/RotationDegree.lean), [TourAssembly](TourAssembly.lean), [UnifiedK5](external-wagner/UnifiedK5.lean) |

## AI assistance

The project used ChatGPT by [OpenAI](https://github.com/openai) to review the written argument, develop the Lean proofs, and run verification checks.
