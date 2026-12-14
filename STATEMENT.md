# 原题与形式命题逐项对照

[Oberwolfach 会议档案](https://oda.mfo.de/handle/mfo/940)的 1985 年第 6 号工作报告第 21 页有 Z. Füredi 署名的问题。它问能否用与最大层基数相等的链数分拆布尔格，使任两条链的点数之差至多一。奇数维的两个中层宽度相同，较低一层的下标为 $\lfloor n/2\rfloor$。[Sudakov–Tomon–Wagner 的猜想 1](https://people.math.ethz.ch/~sudakovb/uniform-chain-decompositions.pdf#page=2)明确用取整后的平均长度表述。

## 对照

| 原题要求 | 随附 Lean 命题中的表达 | 排除的弱化 |
| --- | --- | --- |
| 任意 $n$ | `Furedi.furedi (n : ℕ)` | 没有奇偶、下界、证书、外部计算的假设。另含零维。 |
| $n$ 元集的全体子集 | `Finset (Fin n)` | 不限于中间各秩。每个有限 $n$ 元集重编号后与此表示等价。 |
| 中层大小的链数 | `Fin (n.choose (n/2))` | 自然数除法取下整。每行另有非空证明。 |
| 链 | 对行中任意两点有 `X ⊆ Y ∨ Y ⊆ X` | 同行内所有点两两可比。原题允许跳秩。 |
| 分拆 | `∀ X, ∃! i, X ∈ C i` | 没有例外点。同一行作为有限集也不能重复计点。 |
| 均衡 | `∀ i j, (C i).card ≤ (C j).card + 1` | 互换两个指标就有另一方向，因而等价于绝对差至多一。 |
| 长度 | `(C i).card` | 按链中的集合数计。 |
| 最优性 | `Furedi.optimal` 后半 | 比较一切覆盖，允许空行、重叠，不可能用更少链。 |

取最小行长 $k$。非空行数为 $W>0$，所有行只能长 $k$ 或 $k+1$，且至少有一行长 $k$。若 $r$ 行长 $k+1$，则 $0\le r<W$，唯一覆盖给出 $2^n=kW+r$。所以 $k=2^n\operatorname{div}W$、$r=2^n\bmod W$。由此可以把长行挪到前面，反过来该标准次序立刻满足均衡。`Furedi.labeled` 允许长行以任给的次序出现。

## 关键量词

[主模块](lean/Furedi.lean)中的 `Furedi.extend_every_matching` 先给定从 $L_m$ 到 $L_{m+1}$ 的任意双射，再假设它的每一对均满足包含。输出的行直接由 $L_m$ 索引，逐个证实 $z$ 和 $\pi(z)$ 同属第 $z$ 行。这个更强版本的维数前提为 $n=2m+1\ge53$。`Furedi.furedi` 的维数没有这个限制。

原题没有要求链必须饱和、对称或按给定链名指定中央点。更一般的 Griggs 问题还允许不均衡的长度表。本稿的全维结论不意味着对每个满足主序条件的表都可以分拆。

## 证明结构与信任范围

1. 由 [GFiniteAll](lean/GFiniteAll.lean) 的 `balancedMin_iff_large_odd`，通过 52 维的有限证书、零维和奇升偶复制，只剩奇数维从 53 起。
2. [FullAssemble](lean/FullAssemble.lean) 的 `central_from_53` 把余下奇数维分为 53 到 4201 和 4203 起。前一段由 [XAComplete](lean/XAComplete.lean) 处理。
3. 对后一段，[FullStrips](lean/FullStrips.lean) 按真实整数商 $h$ 选取相应区间或无限尾部的定理。[Furedi](lean/Furedi.lean) 的 `all_checks` 消去最后两个数值前提。
4. 每维得出到全体子集的行位置双射，随后转为有限集。无序链集版 `Verify26.confirm` 还用非空性和逐点唯一性证明行索引映射为单射。独立审稿材料另外检查类型及证明依赖。

形式化不裁定首创性，也不替代人类同行评审。对实现和外部依赖的假设，见各复核目录。
