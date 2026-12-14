# 53 至 120 维的紧凑证书

[XSData.lean](lean/XSData.lean) 覆盖从 53 至 119 的全部 34 个奇数维。每个维数都直接在原链上切段，**没有跨原链移动，也没有远跳重接组**。外段与内带相连时仍允许跳秩。每个奇数维的目标是保留任给的两中央秩包含完美匹配。随后用 `BalancedMin.even` 沿一个新坐标复制分拆，覆盖 54 至 120 的所有偶数维。

本节的整数库存与匹配估计分别核验。`Furedi.Outer.smallByHalf` 给出 `ValidSmall (2*m+1) m (shortBase (2*m+1))`，适用范围为 $26\le m\le59$。它提供 [XAInput](lean/XAInput.lean) 定义的 `ShortTickets` 和在每个保持原链顺序的传递关系下均可用的 `AbstractFlexible`。各维对应的 `CardTest` 由 `XAScore` 文件给出。二者使用同一个 $n,m,q$，共同提供中央拼合所需的输入。

## 链顶怎样容纳空项

设 $n=2m+1$，$N_r=\binom nr$，$W=N_m$。生成器取
$$
 h=\left\lfloor2^{n-1}/W\right\rfloor,\qquad q=m-h,\qquad
 P=N_q,\qquad e=N_{q+1}-P .
$$
每条外带原链有一个链顶，故共有 $P$ 个链顶。每条链顶的第一个零类型请求作为指定代表，提供首步的完整 $L_q$。其余零类型请求恰有 $e$ 个。`long` 决定固定项在类型数之外是否多占一点，`style` 决定零类型还能出现在哪些位置。

**方式 0。** 每个实际原链的首段含一个零标签，或在首段前面插入一个不占点的固定零标签。首段之后的各段不含零。首段若为 $(0,0)$ 可交换对，它就在该链顶再用一个零请求。记这样的链顶数为 $b$。此外有 $d$ 个空固定零项，它们只在 `long=false` 时出现。本批证书逐维检查 $N_{q+1}\le2N_q$，所以
$$
 P+b+d\le N_{q+1}\le 2P,\qquad d\le P-b.
$$
[XSTop.lean](lean/XSTop.lean) 中的 `Short.free` 从第一槽标签计数及上式得到一个从 $d$ 个空项到未占用链顶的单射。长度零的项不占实际点，其标签仍有一个确定的代表。

因此方式 0 的全部 $e$ 个**额外**零请求都在秩 $q$，同一点最多出现一次。这个上界已扣除每条链顶必有的第一份零请求。不同类型可以共用链顶，不会改变零类型的重数。空项的链顶在随机放置原链前已经选定。

**方式 1。** 只用于 `long=true`。第一段恰有一份零类型请求，链顶不会再有额外零请求。其他零请求只可能出现在秩至多 $q-1$ 的点上，允许恰在 $q-1$。两种方式下每个位置、每个正类型的额外请求都至多两份。[XSTickets.lean](lean/XSTickets.lean) 的 `Short.Placement.tickets` 核实这两种情形。空项由 `Cuts.simple` 表示成空区间，故不影响覆盖或区间互斥。

这与 [121 至 4202 维方案](FT_COMPACT.md) 的空项约定有实质区别。后者从秩 $q-5$ 取不同的虚代表，本批数据中第 63、65、91 维的 $d$ 均大于 $N_{q-5}$。例如 $n=63$ 时 $q=26$，有
$$
\begin{aligned}
 P&=357174975294274221, & b&=19287506485400485,\\
 d&=112999521401367745, & N_{21}&=27619435402363035 .
\end{aligned}
$$
此时可用链顶有 $337887468808873736$ 个，足够容纳这些空项。

## 数值范围与检查路径

下表每行只计奇数维。$K$ 是原链保留前缀的最大长度。完整模板按形状与精确整数重数合并，同长的原链通过等势纤维分配模板。首行的 $h=4$ 从 $n=53$ 开始，`shortBase` 的两个切换点为 61 和 89。

| 奇数维 | $h$ | $q$ | `long` | `style` | $K$ | 维数条数 |
| --- | ---: | --- | --- | ---: | --- | ---: |
| 53–61 | 4 | 22–26 | true | 1 | 17–19 | 5 |
| 63–75 | 5 | 26–32 | false | 0 | 18–20 | 7 |
| 77–79 | 5 | 33–34 | true | 0 | 21 | 2 |
| 81–89 | 5 | 35–39 | true | 1 | 21–23 | 5 |
| 91–105 | 6 | 39–46 | false | 0 | 22–24 | 8 |
| 107–111 | 6 | 47–49 | true | 0 | 24–25 | 3 |
| 113–119 | 6 | 50–53 | true | 1 | 25–26 | 4 |

[XSInput.lean](lean/XSInput.lean) 中 `Short.check` 用整数递推的二项式系数、精确原长人数和类型人数检查库存。它复用了 `FTPoly` 的无进位编码与 `FTHarvest` 的截断尾部还原。`Short.Plan.rows` 把长度列还原成每一条有编号原链上的完整分段。[XSSound.lean](lean/XSSound.lean) 用 `Short.from_rows` 证明这些分段在任意保持同杆顺序的传递关系下可分给标签，再由 `Short.checked` 导出 `ValidSmall`。

每个外段都是单个固定项或一对可交换项。交换点的归属可以在中央匹配确定后选择。空项只占标签，首步的完整 $L_q$ 只作代表。内带实际点从 $L_{q+1}$ 开始。取得匹配还需要逐维的概率费用检查，例如 `small63` 与 `bound63` 分别证明 `ValidSmall 63 31 26` 和 `CardTest 63 31 26`。`CardTest` 在 [XAMetric.lean](lean/XAMetric.lean) 中定义，首步只有一个额外零指标族时，使用 [XASpecial.lean](lean/XASpecial.lean) 的专门估计。

## 复现

以下命令从仓库根目录运行。Python 3.9 及以上版本只需标准库。脚本使用同目录的 [restore_ft.py](scripts/restore_ft.py) 还原线性流的整数份数、切段和同长模板之间的修正。没有求解器依赖。

~~~sh
python3 -B -I scripts/restore_short.py --check lean/XSData.lean
python3 -B -I scripts/restore_short.py --output regenerated-XSData.lean
~~~

`--check` 逐字节比较，`--output` 只创建新文件。默认输入为 [proof/small.jsonl](proof/small.jsonl)，也可通过 `--input` 指定同一文件的位置。输入保留了探索时的 41 至 119 维共 40 条原始记录，脚本只取 53 至 119 维。41 至 51 维的六条试验记录不用于本节的声明。

| 文件 | 字节数 | SHA-256 |
| --- | ---: | --- |
| `proof/small.jsonl` | 64,328 | `e2c62f583b549fcef2aceee044c6ea94960425d304358e038dd24593186a9c47` |
| `lean/XSData.lean` | 84,837 | `fc9b855b6af46b89e3f9c4535980a3231ae45eab5821ac90f4c7356be74ec20c` |

若只核对库存和一个维数的匹配费用，可在仓库指定的带 #8060 修复的 Lean 4.19.0 环境中执行

~~~sh
cd lean
LEAN_NUM_THREADS=2 lake --no-cache build +XSData +XAScore61
lake env lean -s65536 --stdin <<'LEAN'
import XSData
import XAScore61
open Furedi.Outer
#check small63
#check bound63
#check smallByHalf
#print axioms Short.free
#print axioms Short.Placement.tickets
#print axioms Short.checked
#print axioms smallByHalf
#print axioms bound63
LEAN
~~~

这一命令检查局部输入。整段结论还需汇总入口将每个 `CardTest` 与相应的 `ValidSmall` 合并，并调用偶维复制定理。每个 `small<n>` 的整数条件都由 `by decide +kernel` 验证。脚本还原正确性不会被当作 Lean 假设。

## 压缩收益

`XSData.lean` 共记录 1156 条带重数模板，覆盖 34 个奇数维。五个 `XS` 文件的源代码共 100,433 字节，九份 `XAScore` 数据共 3,333 字节。这些数字不含共享数学库、其余概率证明和构建产物。

旧有限证明从 `GFiniteAll` 的 0 至 52 维扩展到 `GFiniteThrough120` 时，本地项目导入闭包增加了 756 个 Lean 文件，合计 797,225,699 源码字节。采用本节证明后，只需保留旧版 0 至 52 维部分，并让 53 至 120 维与更高维共用整数模板、负相关抽样和包含匹配引理。旧版 0 至 52 维的本地导入闭包为 23 个文件、2,302,147 源码字节。这里比较的是未压缩的 `.lean` 源文件，完整发布包还包含其他证明、校验脚本及说明。

