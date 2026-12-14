# 从整数人数表到两条排序配对轴

本说明解释 `Furedi.Outer.Design` 下的整数归约。高维部分要解决两个不同的问题。原链怎样按长度分给主段，决定了外带还缺多少点、能供给多少点。余缺怎样重接，还须检查供需体积相交时的秩间隔。下文给出第一个问题的完整整数公式，并说明如何把它交给第二个问题的区间检验。121 至 4202 维的直接证书另见 [FT_COMPACT.md](FT_COMPACT.md)。

## 1　入口与记号

对于奇数维 $n=2m+1$，记 $N_i=\binom ni$、$W=N_m$，并置
$$
2^{n-1}=hW+X,\qquad 0\le X<W,\qquad q=m-h.
$$
固定项的长短由 $c\in\{0,1\}$ 选择。$c=0$ 要求 $2X\le W$，$c=1$ 要求 $W\le2X$。取等时两种选择都可用。`long` 是 $c=1$ 的布尔标志。`Base` 允许 $X\le W$ 作为较弱的输入，实际带余除法给出严格不等式。

[DWStart.lean](lean/DWStart.lean) 的 `all_bases` 由 $n\ge4203$ 及奇数维条件得到 [HGBasic.lean](lean/HGBasic.lean) 的 `Base`，其中 $h\ge40$。主补项的分类和计数统一由 `Base.book` 给出。`HG` 模块提供这一通用代数，`GM` 模块使用高度 400 起的统一估计，`IM` 模块处理高度 40 至 399 的有理数区间。

| 待查性质 | Lean 入口 |
| --- | --- |
| 主项人数、交换数、类型逐项匹配 | [HGMain](lean/HGMain.lean)、[HGBook](lean/HGBook.lean) 中的 `Base.book` |
| 补段长度分布、体积 | [HGWeight](lean/HGWeight.lean) 的 `additions_error`、`volume_exact` |
| 取整与局部符号判据 | [HGRounding](lean/HGRounding.lean)、[HGSigns](lean/HGSigns.lean)、[HGStep](lean/HGStep.lean) |
| 原长、目标长及其配对矩阵 | [HGPaid](lean/HGPaid.lean)、[HGSorted](lean/HGSorted.lean)、[HGPositions](lean/HGPositions.lean) |
| 两个转折位置和补段体积 | [GMSigns](lean/GMSigns.lean)、[GMExtras](lean/GMExtras.lean) |
| 单个中段区间的语义 | [IMNarrowSound](lean/IMNarrowSound.lean)、[MISound](lean/MISound.lean) |

下文的自然数减法用 $(x-y)_+=\max(0,x-y)$ 表示。`psi` 的值是有符号整数，允许为负。`before f k` 始终表示 $\sum_{i<k}f_i$，因此第 $i$ 类在排序轴上占半开区间 $[\operatorname{before}(f,i),\operatorname{before}(f,i+1))$。

## 2　主段及其精确舍入

外带原长 $i$ 的条数记为 $s_i$。令 $N_{-1}=0$，则
$$
s_i=N_{q+1-i}-N_{q-i}\quad(1\le i\le q+1),
$$
区间外取零。类型零共需 $N_{q+1}$ 份，正类型 $1\le t<h$ 各需
$b_t=N_{q+t+1}-N_{q+t}$ 份。`rods` 和 `FiniteTable.demand` 分别表示这两个数组。

写 $P=N_q$、$P_0=N_{q-1}=P-s_1$、$e=N_{q+1}-P$、$E=\min(X,W-X)$。每条原链顶先占用一个类型零标签。长度一的主段有 $s_1$ 个，其中 $U=\min(E,s_1)$ 个是 $(0,0)$ 交换对。余下 $s_1-U$ 个，在固定短模式放固定零与固定一，在固定长模式只放固定零。它们另占用的类型一数为
$r_1=(1-c)(s_1-U)$。

余下的 $P_0$ 个主段取最大的 $P_0$ 份正类型。严格小于 $t$ 的已选正类型数及恰为 $t$ 的人数为
$$
 C(t)=(P_0+N_{q+\min(t,h)}-W)_+,\qquad
 c_t=C(t+1)-C(t).
$$
`Base.spare` 保证 $C(2)=0$，因此 $c_0=c_1=0$。这避免了与长度一主段争用类型一。`picked_formula` 还给出
$$
 c_t=\min\{b_t,(P_0+N_{q+t+1}-W)_+\}\qquad(1\le t<h).
$$

交换数按如下三部分分配。
$$
 Z=\min(P_0,(E-s_1)_+),\qquad E'=(E-P)_+,\qquad U+Z+E'=E.
$$
前两部分供主段使用，$E'$ 留给补段。令
$$
 \lambda=Z/P_0,\qquad
 C_p(t)=\lfloor C(t)Z/P_0\rfloor,\qquad
 p_t=C_p(t+1)-C_p(t),\qquad f_t=c_t-p_t .
$$
[HGCounts](lean/HGCounts.lean) 证明 $P_0>0$、$0\le p_t\le c_t$、$\sum p_t=Z$。因此 $p_t$ 个 $(0,t)$ 交换对和 $f_t$ 个固定零加固定 $t$ 都有非负整数重数。两种主段长度分别为 $t+1,t+2c$。以越界项为零，
$$
 T_i=\mathbf{1}_{i=1}s_1+p_{i-1}+f_{i-2c}
$$
恰为目标长度 $i$ 的人数。`Base.targets` 给出这条逐项等式。

设 $M_i=\lambda c_{i-1}+(1-\lambda)c_{i-2c}$。由于每个累计下取整的有符号误差均在 $(-1,0]$，逐项相减给
$$
 |T_i-M_i|<2\quad(i\ge2),\qquad
 |T_{i+1}-T_i-M_{i+1}+M_i|<4.
$$
累计公式中两个下取整误差相减，绝对误差严格小于 1。

## 3　补项、奇数余项和体积

余下各类型人数 $a_t$ 是 `auxCount`。由 [HGExtra](lean/HGExtra.lean) 可直接计算
$$
 a_0=e-U,\qquad
 a_t=\left(\min\{b_t,(W-N_{q+t}-P_0)_+\}
                  -\mathbf{1}_{t=1}r_1\right)_+
       \quad(1\le t<h).
$$
取其中类型最小的 $2E'$ 份用于配对。`pair_room` 证明人数足够。定义
$$
 u_t=\min\!\left(a_t,\left(2E'-\sum_{j<t}a_j\right)_+\right),
 \qquad v_t=a_t-u_t .
$$
$v_t$ 是固定补项数，$u_t$ 是入对的标签数。先放 $\lfloor u_t/2\rfloor$ 个同类型交换对。每种类型至多剩一个标签，且剩余标签总数为偶数。`crossIso` 将这些剩余标签与一组带左右标记的交换对端点一一对应。跨类型对的次序无须预先指定。

记 $A_d$ 为长度 $d$ 的补段数，令
$F_d=\sum_{t+c=d}v_t$、$J_d=\sum_{2t+1=d}u_t$。则
$$
 |2A_d-2F_d-J_d|\le h.
$$
每个奇数余项至多减少一个同类型计数单位，所有跨类型对合计至多增加 $h$ 个同样的单位。若所有参与配对的类型都满足 $2t+1\le d_{\max}$，则任意两个余项配对的长度 $t+t'+1$ 也不超过 $d_{\max}$。这正是 `additions_support` 对跨类型项所用的理由。

补段总点数 $V$ 由 `volume_exact` 给出
$$
 V=\sum_d dA_d=\sum_{t<h}t\,a_t + E' + c\sum_{t<h}v_t .
$$
空固定零项的长度为零，不消耗实际格点。主段及补段的类型总数、交换数和此体积公式只涉及整数。`RWCensus` 及 `RWVolume` 将类型与交换数守恒转换为外带总点数守恒。

## 4　符号区间与预留

令 $z_i=T_i-s_i$，$j_0=\lfloor h/2\rfloor$。`SignTest` 检查三种条件。

* $z_{j_0}>0$。
* 当 $2\le i<j_0$ 时，$z_i>0$ 推出 $z_{i+1}>0$。
* 当 $j_0\le i\le h$ 时，$z_i\le0$ 推出 $z_{i+1}\le0$。

可取 $a$ 为第一半最后一个非正位置，$b$ 为第二半最后一个正位置。`SignTest.turns` 证明
$1\le a<j_0\le b\le h+1$，并给出较弱的区间符号
$$
 i\le a\ \text{或}\ i>b\ \Longrightarrow z_i\le0,\qquad
 a<i\le b\ \Longrightarrow z_i\ge0 .
$$
首位 $T_1=s_1$ 保证左侧取值集合非空。最后一项以后 $T_i=0$。

每个长度先抵消 $\min(s_i,T_i)$ 份。`Book.rawRows` 和 `Book.rawCols` 分别是 $r_i=(s_i-T_i)_+$ 与 $g_i=(T_i-s_i)_+$。预留方案在 [RWParameters](lean/RWParameters.lean) 与 [RWFlow](lean/RWFlow.lean) 中定义。取 $B_*=\lceil2W/n^2\rceil$，每个周期长度 $C_d$ 需要满足 $C_d\bmod d=1\bmod d$。其作用是让一个周期中的每种正切分都可形成足够大的重接组。记各原长、各目标长被预留掉的人数为 $\rho_i,\gamma_i$。`Paid` 要求逐项 $\rho_i\le r_i,\gamma_i\le g_i$，`reserved_balance` 证明两侧扣除的总数相同。故 $r'_i=r_i-\rho_i,\ g'_i=g_i-\gamma_i$ 的总人数相同。

## 5　四个严格前缀与整数配对

取 $\operatorname{tail}(i)=N_{q-i}$ 当 $i\le q$，否则为零。按约定 $\Psi_i=\sum_{j\le i}z_j$。[HGCumulative](lean/HGCumulative.lean) 的精确式为
$$
 \Psi_0=\Psi_1=0,\qquad
 \Psi_i=\operatorname{tail}(i)+C_p(i)+C(i+1-2c)-C_p(i+1-2c)-P_0
 \quad(i\ge1).
$$
当 $i\ge h+1$ 时这就等于 $\operatorname{tail}(i)$。累计近似只需把 $C_p(i)-C_p(i+1-2c)$ 换成两项对应的实数比例之差，误差如第 2 节所述。

记 $x=(k-1)_+$，$R(k)=\sum_{j<k}\rho_j$，$G(k)=\sum_{j<k}\gamma_j$。[HGPositions](lean/HGPositions.lean) 给出扣除预留后的严格前缀
$$
\begin{aligned}
 L_r(k)&=-\Psi_{\min(x,a)}-R(\min(k,a+1)),\\
 H_r(k)&=\Psi_b-\Psi_{\max(x,b)}-R(k)+R(\min(k,b+1)),\\
 P_g(k)&=\Psi_{\min(b,\max(a,x))}-\Psi_a-G(k).
\end{aligned}
$$
令 $L=L_r(q+2)$，则低部、高部目标前缀为
$$
 L_g(k)=\min(P_g(k),L),\qquad H_g(k)=(P_g(k)-L)_+.
$$
以上各式对 $k=0$ 也成立。前缀的相邻差就是 `Axes` 的 `lowRod`、`highRod`、`lowGoal`、`highGoal` 四个人数函数。

对两条等总量的严格前缀 $F,G$，令
$$
 O_{ij}=\big(\min(F(i+1),G(j+1))-\max(F(i),G(j))\big)_+ .
$$
[HGQuantile](lean/HGQuantile.lean) 按半开区间交长构造整数矩阵。按行和按列求和正好还原相应人数，且 $i<i'$、$O_{ij}>0$、$O_{i'j'}>0$ 推出 $j\le j'$。[HGSorted](lean/HGSorted.lean) 分别对低部和高部使用这条定理，再加回同长抵消的对角项。低部非零项满足 $i\le a<j\le b$，高部非零项满足 $j\le b<i$。两类项互不混淆，连同原有的预留项得到 `Flow.row` 和 `Flow.col`。`Sorted.axes` 把这两份矩阵送入后续的需求体积与供给体积检验。

## 6　统一高度估计

`HGHigh` 系列给出 $h\ge10000$ 的较紧界。`GM` 系列将同一整数构造推进到 $h\ge400$。两套界的归一化分母均为 $Wh$，表中补段长度仅指正长度补段。

| 条件 | $a/h$ | $b/h$ | $V/(Wh)$ | 补段长度上界 |
| --- | --- | --- | --- | --- |
| $h\ge10000$ | [0.1188, 0.1204] | [0.8810, 0.8835] | [0.0048, 0.0061] | $0.27h$ |
| $h\ge400$ | [0.1100, 0.1300] | [0.8740, 0.8930] | [0.0042, 0.0068] | $0.27h$ |

以第二行为例。写 $M=m+1$，$R_i=N_{m-i}/W$，$D_i=N_{m+1-i}-N_{m-i}$，其中 $D_0=0$。原长人数是 $s_i=D_{h+i}$（$1\le i\le q$），正类型人数为 $b_t=D_{h-t}$。[DWMedium](lean/DWMedium.lean) 控制 $h^2/M$，[GMScale](lean/GMScale.lean) 对 $0\le i\le4h$ 给出
$$
 \exp\!\left(-0.78551\,\frac{i(i+1)}{h^2}\right)
 \le R_i\le
 \exp\!\left(-0.78147\,\frac{i(i+1)}{h^2}\right).
$$
由 $D_i(M-i)=2iN_{m-i}$ 及其相邻差分恒等式，[GMEval](lean/GMEval.lean) 对 $hD_i/W$、$h^2(D_{i+1}-D_i)/W$ 给出同一坐标格上的包络。指数函数上下界使用 [DWRound](lean/DWRound.lean) 的整数反复平方，分母 $10^{18}$，每步向外舍入。

* **类型激活。** $10000t\le1125h$ 时 $c_t=0$。$1250h\le10000t$ 且 $t<h$ 时 $c_t=b_t$。这两项由 `GMType` 的两个秩宽比较得到。
* **符号。** `GMCells` 与 `GMGap` 给出 $0.1300\le i/h\le0.8765$ 时 $z_i>0$，以及 $0.8930\le i/h$、$i\le h+1$ 时 $z_i<0$。$2\le i$ 且 $i/h\le0.1125$ 时 $T_i=0$。仅在 [0.1125, 0.1300]、[0.8765, 0.8930] 两个带内用相邻差分。左带用 $c_{t+1}-c_t\ge\min(0,b_{t+1}-b_t)$，因为 $c_t>0$ 时下一项必取满。右带所涉两项均取满。`GMSigns` 将这些界合并，使用 $1/h\le0.0025$ 吸收一步下标的位移。
* **预留支付。** 需要支付的原长位于 [0.06, 0.08] 和 [1.50, 2.10] 乘 $h$ 的范围，目标长位于 [0.15, 0.54] 乘 $h$ 的范围。`Base.mid_margins` 在这三段分别证明可用数至少 $W/(1000h)$。[RWFourPay](lean/RWFourPay.lean) 核实这足够覆盖取整后的预留。
* **体积。** `GMExtras` 在 $1\le t$、$10000t\le1250h$ 证明 $0.7W\le h b_t\le0.8W$。下界取到 $\lfloor0.1125h\rfloor$，扣去至多 $s_1\le W/h$ 个类型一。上界取到 $\lfloor0.125h\rfloor$，再加至多 $W/10$ 个补段奖励点。后者来自 $N_{q-1}\ge0.45W$ 和主段用掉至少 $2N_{q-1}$ 个标签。由 $2\sum_{t=0}^k t=k(k+1)$ 即得表内两个体积界。

`Base.mid_sorted` 和 `Base.mid_additions` 的结论是排序配对、转折区间和补段估计。要推出实际格点的完整分拆，还须对这组数据验证供需体积相交时的窗口条件。

## 7　高度 40 至 399 的区间接口

令 $S=10^{13}$。[RWBand](lean/RWBand.lean) 的 `Band.Holds n x` 表示
$$
 I_{\rm lo}W\le xS\le I_{\rm hi}W .
$$
`Bounds` 给出 $L\le m+1\le U$、余数 $X$ 的区间、$N_{m-i}$ 及 $D_i$ 在 $0\le i\le4h$ 的区间。`MIWidths` 使用
$R_i/R_{i-1}=(M-i)/(M+i)$ 及 $D_i/W=R_{i-1}\,2i/(M+i)$ 递推。[MIHeads](lean/MIHeads.lean) 累加至 $8h$，以几何尾和及固定项模式进一步约束余数区间。

`IMBand` 与 `IMBlend` 对比例和凸组合做向外取整。`IMModel` 的 `Model.chosen`、`Model.aux` 分别包住 $c_t,a_t$，`Model.taken` 和 `Model.fixed` 分别包住 $u_t,v_t$。`Model.additions` 以第 3 节的近似式计算每个长度，再向两侧扩大 $h$ 个区间单位。`IMReview` 的 `review` 逐点核查符号传递、预留支付和补段支持范围。只有相邻两项的符号不能直接分辨时，才用差分比较。其中的 4 个区间单位足以吸收实际取整误差，因为 $W\ge S$。

为使用自然数区间，`translated` 以 $W+\Psi_i$ 代替 $\Psi_i$。`RWShiftModel` 先把 $W-P_0$ 并入各个累计支项，然后再作凸组合。在 $t>2$ 时
$$
 W-P_0+C(t)=\max(W-P_0,N_{q+\min(t,h)}),
$$
在 $t\le2$ 时直接用 $W-P_0$。这避免把同一个 $P_0$ 的两次出现当作两个独立区间。

[IMNarrow](lean/IMNarrow.lean) 给两个转折提出四个端点 $[a_0,a_1],[b_0,b_1]$。[IMBrackets](lean/IMBrackets.lean) 用端点符号证明它们确实包住所选转折。`floorFrom`、`topFrom` 和 `backFrom` 只在必要的小区间内取极值。`checkEnds` 另外核查两项累计不等式，限定低部最大目标和高部最小目标。二分查找只产生候选索引，所有性质由核验后的端点推出。

令 $x=(k-1)_+$。当 $k\ge a_1+1$ 时，高部目标前缀还可直接写成
$$
 H_g(k)=\big((W+\Psi_{\min(b,x)})+R(a+1)-W-G(k)\big)_+ .
$$
[IMNarrowPrefix](lean/IMNarrowPrefix.lean) 的 `adjustedHigh` 使用这个等式消去重复的低部最小值。高部原长超过 $3h$ 的部分放入最后一个无穷上界类，真实上界由 $q+1$ 提供。

[IMNarrowSound](lean/IMNarrowSound.lean) 的 `narrow_sound` 把 `review` 和 `narrowTest` 转成真实 `Flow`、`Axes` 和 `Processed.Sound`。`brief_leaf` 还要求逐格通过 [RWHints](lean/RWHints.lean) 的外段体积、上界位置和各需求长的间隔检验，再推出这一参数区间中每个实际维数的指定中央结论。[MIRange](lean/MIRange.lean) 中的 `Certified` 由空区间、通过检验的非空区间和端点相接的两个整数区间构成。`MISound` 的 `Certified.sound` 给出从区间树到数学结论的归纳证明。每个具体高度还要给出相应的 `Confirm h`。通用的单区间推理本身没有替代这些证书。

## 8　核对声明

在仓库规定的 Lean 4.19.0 修复版环境下，从仓库根目录运行以下命令，可检查这里说明的通用入口。

~~~sh
cd lean
LEAN_NUM_THREADS=2 lake --no-cache build +HGHighExtras +GMExtras +MISound
lake env lean -s65536 --stdin <<'LEAN'
import HGHighExtras
import GMExtras
import MISound
open Furedi.Outer.Design
#print axioms Base.book
#print axioms SignTest.turns
#print axioms Sorted.axes
#print axioms Base.high_sorted
#print axioms Base.high_additions
#print axioms Base.mid_sorted
#print axioms Base.mid_additions
#print axioms Middle.evaluate_sound
#print axioms Middle.narrow_sound
#print axioms Middle.brief_leaf
#print axioms Middle.Certified.sound
#print axioms Middle.solved
LEAN
~~~

这些入口的公理依赖仅包含 `propext`、`Classical.choice` 和 `Quot.sound`。要确认某一整组维数是否全部覆盖，还应检查最终汇总定理的参数范围，并重编其实际引用的所有区间文件。

