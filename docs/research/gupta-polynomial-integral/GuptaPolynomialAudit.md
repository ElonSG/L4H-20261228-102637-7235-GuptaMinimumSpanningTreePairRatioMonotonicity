# Gupta 7235 的固定集阶乘计数与连接多项式

对冻结题面的完全图与一个非空真顶点集 \(S\)，令 \(a\) 为内边数，\(b=|S|(n-|S|)\) 为跨边数。对每个使 \(S\) 连通的内边子集 \(J\)，记 \(j=|J|\)。定义

\[
C_S(q)=\sum_J q^{a-j}(1-q)^j.
\]

`GuptaComponentIntegral.fixedCount_integral` 证明冻结排序中 \(S\) 曾成为分量的比例等于

\[
b\int_0^1q^{b-1}C_S(q)\,dq.
\]

证明把此前核验的 \(j!\,b\,(a+b-j-1)!/(a+b)!\) 逐项对应到单项式的 Beta 积分。完整排序数是所有边数的阶乘。无需构造连续随机权重，也无需引入有关它们排列独立性的假设。 [固定集阶乘公式](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8204271611) · [书面解](https://github.com/lean4human/L4H-20261228-102637-7235-GuptaMinimumSpanningTreePairRatioMonotonicity/issues/2#issuecomment-8189453841)

`GuptaPolynomialEvaluation.lean` 二项展开 \((1-q)^j\)。每个幂积分是 \(\int_0^1q^m\,dq=1/(m+1)\)，因此 `fixedCount_eq_rationalAppearance` 在有理数上给出了同一固定集比例的精确有符号项有限和。

`GuptaSizeIntegral.lean` 定向跨边并使用前置的跨边计数。结合重标号与 \((n-k)\binom nk/n=\binom{n-1}k\)，得到大小频率的积分。`GuptaStandardConnectivity.lean` 将集合的保序编号延伸为内边双射并逐步传递可达路径，建立 \(C_S=C_k\)，这里 \(k=|S|\)。因此 `GuptaWeightIntegral.rankWeight_integral` 证明

\[
B_n=1+\sum_{k=2}^{n-1}\binom{n-1}{k}
  \int_0^1 q^{k(n-k)-1} C_k(q)\,dq.
\]

这是讨论中有限程序所计算的积分表达式。还需要核验以根分量大小为索引的 \(C_k\) 递推及其数组实现，才能把一段程序的输出接到冻结目标。另一个待接点是停车函数与连接多项式的等价。

```sh
sh verify-polynomial-integral.sh /absolute/lean/environment /absolute/pinned/baseline /absolute/size-modules /absolute/rank-modules /absolute/beta-modules
```

脚本从空目录严格编译全部依赖及五个新模块，逐个重放新模块并打印主要定理的公理。 [复验脚本](verify-polynomial-integral.sh) · [冷复验日志](cold-polynomial-integral.log)
