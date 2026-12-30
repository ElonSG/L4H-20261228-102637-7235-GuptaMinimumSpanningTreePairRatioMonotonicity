# Gupta 7235 的 Beta 积分比较

记 \(E_{a,b}H\) 为 \(\operatorname{Beta}(a,b)\) 的密度平均，\(a,b>0\)。对在闭区间连续、开区间可导且导函数可积的 \(H\)，`GuptaBetaDifference.average_sub_succ` 核验

\[
E_{a,b}H-E_{a+1,b}H
=\frac{\int_0^1x^a(1-x)^b(-H'(x))\,dx}{aB(a,b)}
=\frac{b}{(a+b)(a+b+1)}E_{a+1,b+1}[-H'].
\]

这是书面解差分式 (B) 中的 Beta 分部积分。取 \(a=n-k,b=k\)，并把平均除以 \(k^2\)，可得该式的缩放。由 \(H'\le0\) 得差分非负。 [书面解](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8189453841)

`average_difference_upper` 给出不交侧所需的上界。若 \(x(-H'(x))\le sH(x)\) 且 \(s<a+b\)，则

\[
a(E_{a,b}H-E_{a+1,b}H)\le
\frac{sb}{a+b-s}E_{a,b}H.
\]

证明直接用原分部积分，省去密度比单调性的额外引理。记 \(D=\int x^a(1-x)^b(-H')\)、\(J=\int x^{a-1}(1-x)^{b-1}H\)、\(K=\int x^a(1-x)^{b-1}H\)。分部积分给 \(D=aJ-(a+b)K\)，而导数的逐点界给 \(D\le s(J-K)\)。消掉 \(K\) 得 \((a+b-s)D\le sbJ\)。

`log_average_upper` 使用 \(-\log x\le x^{-1}-1\) 及 Beta 递推式核验 \(E_{a,b}[-\log X]\le b/(a-1)\) 对 \(a>1\) 成立。`average_difference_lower` 进而证明，若 \(L\ge0\) 且 \(-H'(x)\ge c-L(-\log x)\)，则

\[
E_{a,b}H-E_{a+1,b}H
\ge\frac{b}{(a+b)(a+b+1)}\left(c-L\frac{b+1}{a}\right).
\]

书面解以更小的 \((b+1)/(a+1)\) 控制同一个对数平均。这里取 \(a=n-k\) 时，随后还要乘 \(1-k/n\)，故对数项的分母 \(a\) 仍给出相同的最终修正系数 \(1/n\)。

现在需要将冻结的出现比例 \(f(n,k)\) 等同于特定停车函数的 Beta 平均，并验证该函数两个导数界及常数求和。本批证明针对满足相应函数假设的全部 Beta 参数。

```sh
sh verify-beta-estimates.sh /absolute/lean/environment
```

脚本从空目录严格编译两个模块，逐一内核重放，并打印主要定理的公理。 [复验脚本](verify-beta-estimates.sh) · [冷复验日志](cold-beta-estimates.log)
