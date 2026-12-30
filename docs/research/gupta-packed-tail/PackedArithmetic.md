# Integer packing for the Gupta finite certificate

For graph size n, let Cₙ be the connected polynomial and Wₙ the weighted polynomial from the fixed-root component recurrence. The exact weight is Bₙ = 1 + ∑ⱼ₌₁ᴰ [Xʲ]Wₙ / j with D = n choose 2. The packed implementation evaluates both polynomials at the integer b = 2ʷ. Each monomial shift is a bit shift, and the signed polynomial coefficients are never individually expanded by the executable.

The proof bounds the sum of the absolute coefficients of either polynomial by 1024ⁿ for n ≤ 250. With P = 2^(10·through+80), the reversed reciprocal polynomial has coefficient ⌊P/(D−j)⌋ at degree j < D and zero elsewhere. Its product with Wₙ has all coefficients bounded by 1024ⁿP. Taking w = 2(10·through+80)+4 ensures that this bound is at most b/4. Rounding the lower digits and then taking a balanced residue therefore recovers the coefficient at degree D exactly. The error in approximating P(Bₙ−1) is at most 1024ⁿ.

The finite checker uses integer enclosures at scale 2⁵⁰. The correctness theorem converts its Boolean result into the frozen adjacent and disjoint comparisons. The anchor theorem converts its final upper endpoint into the rational weight bound used by the certified analytic tails. Ordinary Lean kernel reduction has certified the adjacent steps 3–59 and disjoint steps 4–59. The original full-range kernel process ended without producing a certificate.

[Original problem](https://arxiv.org/pdf/2608.06816v1) · [Written argument and previous numerical program](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8189453841)
