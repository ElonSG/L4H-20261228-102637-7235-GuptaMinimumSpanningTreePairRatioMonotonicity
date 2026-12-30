# A smaller unconditional tail for Gupta's complete-graph ratios

For n≥200, the theorem `strict_tail_twoHundred` proves both strict comparisons in the frozen edge-order model. `frozen_target_of_prefix_200` takes the two finite comparisons below 200. Earlier packages already certify the adjacent steps 3–59 and disjoint steps 4–59.

The adjacent bound keeps the factor x on the left of x(−Hₖ′(x)). The beta integration by parts formula then uses the density with parameters (n−k,k+1), avoiding a factor of 1−k/n in the positive contribution. The accumulated slope loss is bounded by the rational sum of 1/[12(n−k−1)] over sizes 2 through 90. This yields n²(Bₙ−Bₙ₊₁)>2/5 from n=200.

For the disjoint comparison, the bound log 200 ≤ 8 log 2 − 7/32 and monotonicity of log n/n extend the elasticity estimates to n=200. The improved four-band summation yields n(Bₙ−Bₙ₊₁)≤17/500, which gives n(R₁(n+1)−R₁(n))<7/200. The size-60 kernel enclosure implies Bₙ≤1.2161 for n≥60 and R₁(200)>157/200. The ratio identity establishes the strict disjoint comparison.

Use Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Replay the supplied modules in `ReplayOrder.txt` after the portable tail, packed checkpoint and shortcut addenda. These original additions are CC BY 4.0. [Frozen target](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/blob/c7d77b505035cfd020482e0e63839166175e293b/lean/targets/proposition/Target.lean) · [Written proof](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8189453841)

The strict tail now begins at 200 and the remaining kernel comparisons are steps 60–199 for both edge-pair types. This package does not claim the outstanding finite interval. The earlier n=250 kernel attempt was terminated by macOS due to low swap, and its original failure is retained. The n=250 executable results remain separate and cover the complete numerical interval.

To reproduce, first run the [packed replay](../gupta-packed-tail/replay.sh) in the pinned environment. Its first output line after manifest verification names a directory of compiled objects that includes the analytical baseline. Pass that directory and the same environment to `sh replay.sh /path/to/environment /path/to/compiled/objects`. The four modules are rebuilt in an empty directory and rechecked with Lean's kernel.
