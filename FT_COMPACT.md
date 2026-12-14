# 121 至 4202 维的有限证书

[FTComplete.lean](lean/FTComplete.lean) 给出两个结论，命名空间是 `Furedi.Outer.FiniteTable`。

| Lean 入口 | 结论 |
| --- | --- |
| `all_prescribed` | 若 $121\le n=2m+1\le4201$，给定任意两中央秩间的包含完美匹配，都能把它扩张为全格的均衡最少链分拆。 |
| `all_minimum` | 对 $121\le n\le4202$ 的每个整数，`BalancedMin n` 成立。 |

这里一条链的长度是集合个数，链上可以跳秩。`Solved n` 保留奇数维条件和指定中央匹配的结论。[INDefs.lean](lean/INDefs.lean) 中的 `CentralPartition π` 按较低中央秩的点 $z$ 索引链，明确要求 $z,\pi(z)$ 同在该链。它还给出全覆盖、唯一归属、链内可比和任意两链长度相差至多一。`CentralPartition.balanced` 把它转换为按商和余数排列的链长。[GFinite.lean](lean/GFinite.lean) 的 `BalancedMin.even` 沿一个新坐标复制奇数维分拆，得到下一偶数维的结论。这里没有对偶数维附加指定匹配的主张。

## 复现与核对

以下命令从仓库根目录运行。Python 3.9 及以上版本的标准库即可还原源文件。脚本不调用求解器，不读取已有的 Lean 对象文件。

~~~sh
python3 -B scripts/restore_ft.py --input proof/compact-121-4201.jsonl.gz --check lean
~~~

脚本验证解压后的字节串 SHA-256，再依次读取每个奇数维的一条 JSON 记录。相同数据重新压缩后仍能复现。解压后摘要为

~~~text
3c40264f3b9fb2b93a8a37f2210eca58d796e71c588ea47dd0669bae7cd63f4b
~~~

检查通过时，输出应为

~~~text
Matched 126 sources, 6276583 bytes
Odd dimensions 121..4201, 2041 cases, 28 transfer cases, 117 transfer groups
Manifest SHA-256 08e7e1d24d1c8321895109a193c87bf11f19358a97d3424616c107f984284318
~~~

最后一项按文件名字典序，将每个文件的十六进制 SHA-256、两个空格、文件名和换行符依次连接，再取 SHA-256。`--check` 对每份生成文件逐字节比较，也检查这些名称模式下的缺件和多件。

要另存一份还原结果，请选择不存在或为空的目录。脚本会拒绝覆盖已有文件。

~~~sh
python3 -B scripts/restore_ft.py --output restored-ft
python3 -B scripts/restore_ft.py --check restored-ft
~~~

这里的 126 份文件包括 114 份维数数据、10 份 `FTSpan` 分段证明、`FTSmall.lean` 及 `FTComplete.lean`。通用定义和证明仍在仓库的 `lean/` 中。源文件核对与数学核验可分开运行。Lean 构建直接使用已发布的源文件，无需先运行 Python。

按仓库说明配置带 #8060 修复的 Lean 4.19.0 及锁定依赖后，可单独构建有限区间并检查公理依赖。完整的独立复核还需遵循仓库的清洁重编流程。

~~~sh
cd lean
LEAN_NUM_THREADS=2 lake --no-cache build +FTComplete
lake env lean -s65536 --stdin <<'LEAN'
import FTComplete
open Furedi.Outer.FiniteTable
#check all_prescribed
#check all_minimum
#print axioms checked
#print axioms run
#print axioms run_transfer
#print axioms all_by_half
#print axioms all_prescribed
#print axioms all_minimum
LEAN
~~~

上述证明入口的公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。每个 `dim<n>` 的布尔前提由 `by decide +kernel` 归约。`#print axioms` 用来查看定理依赖，单独运行它不会重放缓存中已有的证明。

## 如何找到一行证书

| 范围或类别 | 文件 | 维数条数 | 核验入口 |
| --- | --- | ---: | --- |
| 121 至 277 的所有奇数 | `FTLocal121` 至 `FTLocal261`，起点每次增加 20 | 79 | `checked` |
| 279 至 4201 中无需转接的奇数 | `FTLocal279` 至 `FTLocal4199`，起点每次增加 40 | 1934 | `run` |
| 需要转接的奇数 | `FTMove279`、`FTMove967`、`FTMove1405`、`FTMove1925`、`FTMove2525`、`FTMove3207`、`FTMove3773` | 28 | `run_transfer` |

`FTLocal` 的后缀是分组区间左端，遇到移动行就跳过。`FTMove` 的后缀是组内第一个维数。可直接搜定理名，例如

~~~sh
grep -n '^theorem dim279 ' lean/FT*.lean
~~~

[FTSmall.lean](lean/FTSmall.lean) 中的 `small_by_half` 逐项覆盖 $60\le m\le138$。十段 `span` 证明逐项覆盖 $139\le m\le2100$，最后一段较短。`all_by_half` 用整数不等式把这十一段合并。即使只改动了某个维数的名字或遗漏一行，相应的逐项证明也无法维持原有的覆盖结论。

## 从原输入到整条模板

记 $n=2m+1$、$N_r=\binom nr$、$W=N_m$。生成器将 $2^{n-1}=hW+X$ 作带余除法，取 $q=m-h$。固定项加长标记为 $c=\mathbf{1}_{2X>W}$，对应 Lean 的 `long`。输入另有 `style` 位、预留量指数、截断长 $K$、移动表和四类加权分配表。

1. 在外带 $0,\ldots,q$ 上，出生秩 $r$ 的原链有 $N_r-N_{r-1}$ 条，其中 $N_{-1}=0$。原长为 $q+1-r$。长度大于 $K$ 的链保留顶端 $K$ 点。若 $c=1$ 且原长恰是 $K+1$，只保留 $K-1$ 点，以便余下两点能放一个固定类型一。
2. 从长度 $h+6$ 的保留前缀中，为每对修正模板留出 $2R$ 份，$R=\lfloor W/2^{\mathrm{bit}}\rfloor$。移动组的两端先同时扣除，再把供给侧缩短后的前缀加回待排队列。
3. 表 0 决定每条保留前缀的首段长度，表 1 按剩余长度递减切分，表 2 和表 3 给首段、后段分配标签。若当前类大小为 $C$，各弧正整数权为 $w_j$，第 $i$ 条弧取得
   $$
   \left\lfloor C\frac{\sum_{j\le i} w_j}{\sum_j w_j}\right\rfloor-
   \left\lfloor C\frac{\sum_{j<i} w_j}{\sum_j w_j}\right\rfloor.
   $$
   生成器按队列顺序合并相同的完整模板。只有求得的整数模板进入后续核验。弧权、求权方法和队列选择都不构成定理前提。
4. 首个请求须为类型零。若首段中存在一个零类型，就把它放到首位。若首段没有零且固定项取短，则在前面插入一个不占格点的固定零。`style=0` 时后段不使用零类型。`style=1` 时固定项取长，首段恰有一个零类型，后段允许零类型。额外的空固定零项从 $q-5$ 秩取不同的虚代表。全部实际证书满足这一单份容量约束。

类型 $t$ 的固定项占 $t+c$ 个点。可交换对 $(t,u)$ 占 $t+u+1$ 个点，其中一个点的主人留到两半链选定方向时决定。`FTSlots` 将一个槽的两个标签保留为不同请求。[FTGrid.lean](lean/FTGrid.lean) 证明同一类型、同一实际点的额外请求至多两份，并证明首秩的特殊跳距约束。第一份完整 $L_q$ 只用来标记代表，内带实际顶点从 $L_{q+1}$ 开始。

## 两层编码与最终核验

**单条模板的紧凑表达。** 279 以上用 $(h+1)^2$ 进制，从低位向高位读。单项 $t$ 编为 $t+1$，交换对 $(t,u)$ 编为 $t+1+(h+1)(u+1)$。每个长度列给一个默认模板和若干例外模板。若例外原有 $a$ 份、列中共有 $C$ 份，生成器写入 $\lfloor 2^{64}a/C\rfloor$，Lean 再乘 $C$ 除以 $2^{64}$ 下取整，余数交给默认模板。因此重新编码后的分配允许与原流有微小整数差异。

[FTPacked.lean](lean/FTPacked.lean) 的 `complete` 重新计算修正模板的分配。每对修正模板的份数为 $u,2R-u$。按类型从较大的独立坐标求出 $u$，其余低位先按全用第二种模板计算缺额。在固定长模式，若类型 0、1、2 的缺额为 $r_0,r_1,r_2$，取 $r_0,r_1+r_2,r_1+2r_2$ 作为三对模板的第一种份数。在固定短模式，只修正类型一，其余缺少的零类型用空项补齐。重建公式只负责提出候选。即使自然数减法发生截断，也必须经过下述逐项计数证明。

**整列计数的编码。** [FTCheck.lean](lean/FTCheck.lean) 的基数为 $B=2^{n+4}$，列向量 $f$ 的编码为 $\sum_{i<k}f(i)B^i$。[FTPoly.lean](lean/FTPoly.lean) 证明当每项都严格小于 $B$ 时，编码相等就逐项相等。候选向量的总和由同一多项式在 1 处的值单独约束，目标向量靠二项式系数上界控制。因此这里没有散列碰撞或进位假定。

[FTRecover.lean](lean/FTRecover.lean) 由此读出每个保留长度的人数和每个标签类型的人数。类型零须有 $N_{q+1}$ 份，正类型 $t<h$ 须有 $N_{q+t+1}-N_{q+t}$ 份。转接行的长度人数另用逐列等式检查，类型人数仍使用相同的无进位论证。

**截断尾部。** 设 $H=q-K$，$V=\sum_{r=0}^H N_r$。固定短模式下尾部全由 $V$ 个固定类型一补齐。固定长模式下，尾部总点数为 $V+N_H-N_{H-1}$，其中长度三的块数 $C_3=\binom{n-1}{H-2}$，长度二的块数为 $(V+N_H-N_{H-1}-3C_3)/2$。[FTHarvest.lean](lean/FTHarvest.lean) 用出生秩的奇偶交替和证明这条计数，并排除长度一的余段。[FTRods.lean](lean/FTRods.lean) 与 [FTStock.lean](lean/FTStock.lean) 按长度的等势纤维配对，给每条有编号的原链分配一份模板。

## 117 组移动

所有实际移动都有长度一的接收链。设供给原长为 $j$，移动 $d$ 点，留下正长前缀 $j-d$。该组接收端只放 $(0,d)$ 可交换对，两个请求共用接收链顶作代表。每一组都能选用同一种供给前缀模板。`movingCheck` 要求 $j+2\le K$，从而两端均来自未被截短的原链。组内每份供给、接收各有自己的原链编号。

例如 [FTMove279.lean](lean/FTMove279.lean) 的第一行取 $m=139,q=129,h=10,K=39$。移动三元组的末两项为 $2,100$，编码 100 对应交换对 $(0,8)$，占 9 点。原长 11 的供给链交出末两点，长 1 的接收链扩为 3 点。两端秩分别为 120 和 129，中间取 124 和 125。组人数为 $\lfloor W\cdot43262587415982/2^{54}\rfloor$。

[FTJumpCheck.lean](lean/FTJumpCheck.lean) 对每组检查人数 $B_g$ 满足 $64W\le B_g n^2$，并检验两端的 `SingleZone` 整数条件。[RWCost.lean](lean/RWCost.lean) 将它们提升为每侧费用至多 $167/400$，因此可用两侧费用和的确定性包含匹配定理。`FTAssignment`、`FTLocated` 和 `FTWire` 证明所用原链和区间互不冲突，核实两端的秩以及总容量。[FTTransfer.lean](lean/FTTransfer.lean) 将它们送入共同的概率选择、分数运输、Hall 匹配和中央拼合，得到 `Solved n`。

## 复核边界

生成器运行结果说明公开输入可以还原这些 Lean 源文件。`FTComplete` 的证明还依赖同一项目的通用数学引理和已锁定的 Lean、Mathlib 环境。这里对有限区间的结论不使用更高维的连续估计。其余高度的整数模板见 [INTEGER_BOOK.md](INTEGER_BOOK.md)。

