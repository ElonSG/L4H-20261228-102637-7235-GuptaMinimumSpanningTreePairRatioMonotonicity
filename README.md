# Monotonicity of edge pair ratios in random minimum spanning trees of complete graphs

## Original statement

For the random minimum spanning tree of the complete graph $K_n$, write $p_0(n)$ for the probability of including a fixed edge. Let $p_1(n)$ and $p_2(n)$ be the probabilities of including both edges of a fixed adjacent pair and a fixed disjoint pair, respectively. Are both sequences $p_i(n)/p_0(n)^2$ nondecreasing in $n$, starting at $n=3$ for $i=1$ and at $n=4$ for $i=2$?

## Source or original work

Anish Gupta asks whether the increase observed up to thirty vertices persists for both kinds of edge pair. Table 1 gives selected values and the accompanying data cover the intervening sizes.

## Definitions and assumptions

At each integer size $n$, give the edges of the simple undirected complete graph independent weights drawn from a common atomless distribution. Choose the spanning tree of least total weight, unique almost surely. The two marked edges are distinct. Symmetry gives $p_0(n)=2/n$. The two types of pairs share one endpoint and no endpoints, respectively.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Problem 7.3, monotonicity of both complete-graph pair ratios

https://arxiv.org/pdf/2608.06816v1

Paper 6b3234f605bc58848664f0a1 / 3 / ratios

SHA-256: 43ff5a62a2a788cefc1eaee682e60d9aebcd545d57148889b28f49309caace03

Section 7, Problem 7.3, page 18, final question on monotonicity of both ratios

Both ratios increase for $3 \le n \le 30$ where defined (Table 1); are they monotone throughout their domains?
