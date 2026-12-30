# Unconditional strict tail for the two complete-graph edge-pair ratios

The first-stop parking moments and the packed finite checks at graph size 60 support a strict tail beginning at 250 without a separate numerical premise at size 250. The conditional result `GuptaParkingStop.frozen_target_of_finite_prefix` then requires only the two finite ranges below 250.

The packed check gives B₆₀ ≤ 1368487294489296/2⁵⁰. The normalized component-size difference and its nonnegative terms make Bₙ + 2/n² nonincreasing, so Bₙ ≤ 1.2161 for n ≥ 60. Hence the adjacent ratio at 250 exceeds 157/200. The adjacent tail already uses the certified parking slopes and the lower bound on Bₙ.

For the disjoint comparison, the weighted mass of component sizes 2–4, 2–10 and 2–20 is at least 0.42, 0.54 and 0.59, respectively. The elasticity ratios in those ranges are bounded by 1/249, 1/99 and 1/60. For the remaining sizes the bound is 1/14. Summing over their successive differences gives n(Bₙ−Bₙ₊₁) ≤ 17/500, and therefore n(R₁(n+1)−R₁(n)) < 7/200. The ratio identity now proves the strict disjoint inequality.

[Written proof](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8189453841) · [Frozen target](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/blob/c7d77b505035cfd020482e0e63839166175e293b/lean/targets/proposition/Target.lean)

Compile `GuptaShortcutWeight`, `GuptaShortcutUpper` and `GuptaUnconditionalTail` in that order after the certified analytic tails and packed finite checks. Use Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. New contributions are shared under CC BY 4.0.

## Verification scope

- Ordinary kernel proof through graph size 60 is `GuptaComponentIntegral.frozen_ranges_packed_sixty`. It covers adjacent steps 3–59 and disjoint steps 4–59.
- Ordinary kernel proof for all steps beginning at 250 is `GuptaParkingStop.strict_tail_unconditional`. Its input is only the index and its lower bound.
- The executable runs at graph size 250 succeeded and are recorded separately in the sparse and packed audit logs.
- The remaining ordinary kernel comparisons are steps 60–249 for both ratios. The original full-range kernel process ended without producing a certificate. The complete frozen proposition is reduced to those finite comparisons.

The portable analytic dependency bundle has 66 successful source builds and kernel replays. Use its `SourceDependencies.tsv` and `SourceSHA256SUMS` to pin the common modules. The source manifest here pins the finite arithmetic and the graph-size-60 input.

## Replay from source

This directory adds 19 modules to the [pinned 66-module analytic package](https://github.com/ElonSG/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/tree/2d08c9f93c7f5f1636c5f8f81dc26b50ca6c3937/docs/research/gupta-parking-tails). Use the two directories from the same checkout. Run `sh replay.sh /path/to/lean/environment` here with the pinned Lake environment. The replay checks both source manifests and compiles and replays in declared dependency order. See [integer packing](PackedArithmetic.md) and [source attribution](Attribution.md). Original theorem replay logs are under [evidence](evidence).

The executable check at size 250 used `lean --trust=0 -j1 -DwarningAsError=true --run GuptaPackedFiniteDraft.lean 250` with its imports built. It takes 250 as the last graph size, checks both comparison ranges, and prints the dyadic enclosure at scale 2⁵⁰. This run is separate from the ordinary-kernel evaluation. The full kernel evaluation in the original session 78757 ended with status 137 and produced no certificate. The operating-system kernel logged that it killed this Lean process under low swap. The timestamped excerpt and the Lean process exit record are in evidence.
