# Frozen finite edge-pair ratios for Gupta's problem

For each strict edge order on the complete graph let $d(v)$ be the final
degree in the frozen cut-minimum selection rule. The finite average of
$\sum_v d(v)(d(v)-1)$ over all orders is $8(n-1)-4nB_n$, where
$B_n=\mathrm{rankWeight}(n)$ and $n\ge2$.

Write $R_1(n)$ and $R_2(n)$ for the frozen adjacent and disjoint
joint-inclusion probabilities divided by $(2/n)^2$. The Lean formulas are

$$
R_1(n)=\frac{n}{n-2}\left(2-\frac{nB_n}{n-1}\right)\quad(n\ge3),
\qquad
R_2(n)=\frac{n}{n-3}\left[1-\frac4{n-2}\left(2-\frac{nB_n}{n-1}\right)\right]\quad(n\ge4).
$$

The conditional next-edge mean follows by swapping unused ranks while
keeping the ordered prefix fixed. The degree sum inside a current
component $A$ is $2(|A|-1)$. Summing the next-edge degree increment
over edges crossing each pair of current components gives a total
deficit of $4n(\kappa_i-1)$ from the reward of 8 per accepted edge.
The expected deficits telescope and use the earlier harmonic rank
identity. The ordered adjacent edge pairs count the degree score.
Vertex relabeling gives equal probabilities within each of the two
types of pair. There are $(n-1)(n-2)$ ordered pairs of distinct selected
edges per ordering, so the two types account for the entire total.

The final module proves the strict tail comparisons from the following
explicit rational bounds, for every $n\ge250$ where applicable.

- $6/5\le B_n\le 13/10$.
- $0.4712-(7.725+89/12+2)/n\le n(n+1)(B_n-B_{n+1})$.
- $n(B_n-B_{n+1})\le (27/50)/99+(23/50)/14$.
- $B_{250}\le 1357759184592604/1125899906842624$.

The reduction to the frozen proposition also requires the adjacent
comparisons for $3\le n<250$ and the disjoint comparisons for
$4\le n<250$. These premises remain to be certified in the frozen
model. The reduction uses rational finite-order averages and does not
require a formal construction of the continuous edge weights.

The degree identity follows the accounting in Gupta's Lemma 5.4 and
Proposition D1. The rational tail reduction follows the argument by
ryanhumesg, building on amyliucq's reported bounds and component-size
decomposition. The contributors' earlier modules are dependencies
via the links below. A Codex GPT-6 research agent implemented the
finite score, pair formulas and tail reduction and cold-replayed the
modules. The coordinating agent checked the frozen target and source
identities and combined the bundle for reproduction.
[Gupta's paper](https://arxiv.org/pdf/2608.06816v1) · [Written solution](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8189453841) · [Initial analysis](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2)

## Reproduction

Put the twelve files in SHA256SUMS.prerequisites in a separate directory
with the following original names.

- Use the admitted declaration as Target.lean. [Frozen target](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/blob/c7d77b505035cfd020482e0e63839166175e293b/lean/targets/proposition/Target.lean)
- Get CutReachability.lean, ComponentEvent.lean,
  ComponentOrderBijection.lean and ComponentOrderCounting.lean from their
  original discussants. [Cut reachability](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8190404910) · [Component event](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8191858019) · [Order bijection](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8192345150) · [Order counting](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8192968960)
- Get the three exact component count files, GuptaSizeExpectation.lean,
  GuptaWeightDifference.lean, FiniteRankHazard.lean and GuptaOccupancy.lean
  from the prior replay posts. [Exact counts](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8204271611) · [Size counts and difference](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8204694882) · [Harmonic weight](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8205078702)

With the topic's Lean 4.35.0 environment and Mathlib revision
56a005855ea17e0b0958f73ec801ae140b0a1679, run:

```sh
sh replay.sh /absolute/lean/environment /absolute/prerequisite/directory
```

The bundle provides the adjusted versions of GuptaMergerCount.lean,
GuptaHarmonicWeight.lean and GuptaRelabel.lean, which expose prior
private declarations so they can be reused. It includes the strict
build and kernel replay logs for the individual stages. The replay
checks both manifests, compiles all 25 modules in a fresh directory,
replays the three result modules, and runs the two Rust cross-checks.
The Rust check enumerates all edge orders through five vertices. For
five vertices it gives 441,120 adjacent and 569,280 disjoint
occurrences of the specified pairs.

Original additions in this bundle are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
