# Gupta's component-integral formula

Let $B_n=\mathrm{rankWeight}(n)$ in the frozen edge-order model, and
let $C_k(q)$ be the complete-graph connectivity polynomial in the
probability of an edge being absent. Lean verifies

$$
B_n=1+\sum_{k=2}^{n-1}\binom{n-1}{k}\int_0^1 q^{k(n-k)-1}C_k(q)\,dq.
$$

For a fixed nonempty proper vertex set $S$ with $a$ internal edges
and $b$ crossing edges, its probability of ever appearing as a
component is $b\int_0^1q^{b-1}C_S(q)\,dq$. The contribution of a
connected internal edge subset of size $j$ has factorial factor
$j!b(a+b-j-1)!/(a+b)!$. The beta integral gives exactly this
factor. A finite binomial expansion gives an equivalent rational
sum. Relabeling the vertices of $S$ identifies $C_S$ with $C_k$,
where $k=|S|$. The normalization of the size frequency gives
the prefactor $\binom{n-1}{k}$.

The two beta modules separately verify integration by parts and
conditional upper and lower bounds for successive beta averages.
These steps do not yet establish the hypotheses needed for the
analytic bounds on $B_n-B_{n+1}$. The executable connection
polynomial and finite-range certificate are under development.

The component-size formula and motivating variation are due to Gupta,
with the application to monotonicity credited to amyliucq and ryanhumesg.
A Codex GPT-6 research agent proved and cold-checked the new Lean modules.
The coordinating agent verified the dependency package and combined the
replay. Original additions are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
[Gupta's fixed edition](https://arxiv.org/pdf/2608.06816v1)
· [Written solution](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8189453841)
· [Frozen finite ratios and source dependencies](../gupta-finite-ratios)

With the same prerequisite files and Lean environment described in the
finite-ratios directory, run the following from this directory.

```sh
sh replay.sh /absolute/lean/environment /absolute/prerequisite/directory
```

The included cold replay logs have trailing spaces removed.
