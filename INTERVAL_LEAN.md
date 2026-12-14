# 中间高度的整数区间证书

本节说明高度 $40\le h<400$ 的计算如何进入 Lean 证明。以奇数维 $n=2m+1\ge4203$ 为前提，令
$$
 M=m+1,\qquad W=\binom nm,\qquad 2^{n-1}=hW+X,\qquad q=m-h.
$$
要证明的结论保留任意预先指定的中央两秩包含完美匹配。每个整数区间的结论由 `MIEngine.lean` 中的 `Meets` 表示。下文的 Lean 名称若未写命名空间，均在 `Furedi.Outer.Design.Middle` 中。

## 复算入口

保留两个 Python 生成器和仓库的 Lean 源码、工具链与依赖配置。生成器只用 Python 3 标准库。请使用正常的断言模式。运行下列命令会在 `scripts/` 中重新生成两张 CSV，并在 `lean/` 中重写 360 个高度文件。

```sh
cd scripts
python3 -B _rw_narrow.py
python3 -B form_narrow.py 40 399
```

只想核对现有文件时，第一步生成 CSV 后，可用下面的命令逐字比较生成的 Lean 文本，不改写高度文件。

```sh
python3 -B - <<'PY'
import form_narrow
for h in range(40, 400):
    form_narrow.emit(h, write=False)
PY
```

`form_narrow.py` 读取整张 `_rw_narrow_hints.csv` 并核对摘要。若只重建一个高度的 Lean 声明，仍先生成整张 CSV，再运行 `python3 -B form_narrow.py 40 40`。在仓库指定的 Lean 环境中，依赖模块已编译时，可在 `lean/` 运行 `lake env lean MIPart40.lean` 单独检查高度 40。完整复核还需编译全部高度文件和引用它们的总定理。

| 文件 | 用途 | SHA-256 |
|---|---|---|
| `scripts/_rw_narrow.py` | 整数搜索与两张表的生成器 | `f5b6a4a0e69578b668730baa2273e5e995f35288bdfee50df618da95c6f8f459` |
| `scripts/_rw_narrow.csv` | 端点和箱数清单 | `eae86048bcd5929dd3bab6b64b62aac94f6472bab66a5c660639e256ba020363` |
| `scripts/_rw_narrow_hints.csv` | 端点、箱数和三列压缩候选值 | `5c85a329a1caacf602526c2fd894586c8313926b68acbfe090d004092d670ae3` |

两张 CSV 均可重建。完整表有 4109 个叶区间，其中 720 个走空区间分支，3389 个走实际检查分支。表的行数和摘要只标识这次搜索结果。结论所需的覆盖及不等式由内核检查生成的声明。

## 1　整数维数覆盖

`MIWorld.lean` 的 `window` 由半格体积和 Wallis 界限制真实的 $M$。结合 $n\ge4203$，每个高度需要覆盖闭整数区间
$$
 \max\!\left(2102,\left\lfloor\frac{10^{10}h^2}{7853981634}\right\rfloor\right)
 \ \le M\le
 \left\lfloor\frac{10^{10}(h+1)^2}{7853981633}\right\rfloor.
$$
对固定短项方式 `long=0` 和固定长项方式 `long=1` 各覆盖一遍。前者满足 $2X\le W$，后者满足 $W\le2X$。等号可用任一方式。

每行的前五列为 `h,long,L,U,method`。本行覆盖 $L\le M\le U$，即奇数维 $2L-1$ 至 $2U-1$。`method=0` 表示余量区间与该方式不相容。正数表示低、高两张分位表各自的初始箱数。`_rw_narrow.py` 的 `center` 估计方式分界，`combine` 搜索能通过检查的右端点，再尝试较少的箱数。即使搜索没有找到最宽的可行区间，也不影响证书。生成时检查每段非空、第一段始于左界、每一段的左端等于前一段右端加一，并检查最后一段终止于右界。

`MIRange.lean` 用带端点参数的 `Certified h phase L U` 记录证书。相邻的 $[L,R]$ 与 $[R+1,U]$ 通过 `Certified.link` 合并。每个 `MIPart<h>.lean` 中的 `height<h> : Confirm <h>` 用 `duplex` 合并两种方式，目标类型固定了所需的首尾端点。这样，Python 的分段搜索、二分选择和行序都可以由其他产生同类有效证书的算法替换。

## 2　每个叶区间的数值含义

整数尺度为 $S=10^{13}$。`RWBand.lean` 的 `Band.Holds n x` 表示 $lW\le xS\le rW$。`MIWidths.lean` 从 $R_0=1$ 开始，用区间端点 $L,U$ 分别计算递推式的下界和上界，向外舍入。
$$
 R_i=\frac{\binom n{m-i}}W=R_{i-1}\frac{M-i}{M+i},\qquad
 D_i=R_{i-1}\frac{2i}{M+i}.
$$
$D_i$ 是相邻秩人数差除以 $W$。`MIHalf.lean` 与 `MIHeads.lean` 把 $\sum_{i=0}^{8h}R_i$ 与几何尾界合用。尾和至多为 $R_{8h}(U-8h-1)/(16h+2)$。减去 $h$ 后与方式允许的半区间相交，得到 `remainder`。若其上端小于下端，`vacuous` 与 `empty_leaf` 排除这一整行。

非空行的两个布尔判据各自生成一条 `by decide +kernel` 证明。

* `admissible` 调用 `review`。它检查原长人数与目标人数之差的两次转折、预留库存是否足够、剩余单项和对的长度上界。相邻符号不确定时使用差分界。累计取整的误差已经包括在 `IMModel.lean`、`IMCounts.lean`、`IMReview.lean` 中。
* `precise` 先检查转折点和目标切分点的包络，再在 `narrowTable` 上执行 `Processed.hinted`。实际的四条累计人数轴由 `IMNarrowSound.lean` 中的 `narrow_sound` 联系到数值表。

有两个消去重复区间误差的恒等式。设 $P=\binom n{q-1}$，主段正类型严格前缀为 $C(t)=(P+\binom n{q+\min(t,h)}-W)_+$。则
$$
 W-P+C(t)=\max\left(W-P,\binom n{q+\min(t,h)}\right).
$$
`RWShiftModel.lean` 先在凸组合的两端加入同一平移量，再混合两端，因此每个分支只需对 $P$ 取一次区间界。对于 $t\le2$，由已证的 $C(t)=0$ 直接用 $W-P$。

令 $\Psi_i=\sum_{j\le i}(T_j-s_j)$，其中 $T_j$ 是主段长为 $j$ 的人数，$s_j$ 是原长为 $j$ 的人数。设两处实际转折为 $a,b$。按长度的严格前缀 $k$ 对应累计差下标 $k-1$，约定 $k=0$ 时下标取零。在前缀越过第一转折后，高部目标人数的截断差中，原正目标累计量与低部总人数共有的谷底项相消。令 $T(r)=W+\Psi_{\min(r,b)}$，$A_L$ 表示全部低部预留，$A_P(k)$ 表示已预留的目标严格前缀，结果为
$$
 \bigl(T(k-1)+A_L-W-A_P(k)\bigr)_+.
$$
`IMNarrowPrefix.lean` 只在已确认 $k\ge a_{\rm hi}+1$ 的范围使用此式。其他位置仍用非负截断差。二分得到的转折包络和目标端点都须经过 `checkBracket` 和 `checkEnds`。

## 3　预留、专用条带和体积扣减

写
$$
 I=\lfloor h/10\rfloor,\quad J=\lfloor2h/5\rfloor,\quad K_0=\lfloor19h/10\rfloor,
 \quad d_0=\lceil9h/100\rceil,\quad d_1=\lfloor46h/100\rfloor,
 \quad B=\lceil2W/n^2\rceil.
$$
对 $1\le d\le d_1$，取 $C_d=1+d\lceil(\lceil6h/5\rceil-1)/d\rceil$。它满足 $C_d\ge d$，且 $C_d\equiv1\pmod d$，包括 $d=1$ 的情形。

* 当 $d\ge d_0$ 时，预留 $C_dB$ 条原长 $I$ 的杆取目标 $I+d$，并取 $dB$ 条原长 $J+C_d$ 的杆放长度 $J$ 的主段。
* 小于 $d_0$ 的长度只供应补段。若该长度有至少 $C_dB$ 个补段，则预留同样的供给杆。若不够，则每个补段在一条原长 $K_0$ 的杆上紧接主段单独取足 $d$ 点，只有深度 $J+d$ 以后的余量再进入普通供给。

在周期分支，每轮 $d$ 条长 $C_d$ 的条带按体积连续排开。第 $p$ 个内部接缝满足 $pC_d\bmod d=p$，所以 $p=1,\ldots,d-1$ 的每种切分各有一个例子。重复 $B$ 轮后，各非空切分组均达到所需人数。`RWBatch.lean`、`RWReserve.lean`、`RWPeriodic.lean` 还证明专用分支不会产生新切分。

设 $n_{\min}=2L-1,n_{\max}=2U-1$。正整数系数 $c$ 的预留量 $cB$ 在单位 $W/S$ 下使用
$$
 \operatorname{pad}(c)=
 \left[\left\lfloor\frac{2cS}{n_{\max}^2}\right\rfloor,
       \left\lceil\frac{2cS}{n_{\min}^2}\right\rceil+1\right].
$$
零系数单独取零。上端多出的一单位支付先把 $B$ 取整再乘 $c$ 的误差。`RWPad.lean` 证明
$$
 \mathrm{spec}=\sum_{1\le d<d_0}C_d\le
 \mathrm{rc}=\sum_{1\le d<d_0}dC_d\le h^3,
 \qquad h^3S<W.
$$
小长度的供给按两种分支的可能最大量作包络。对普通需求的前置体积下界，还要扣除已用补段和可能提前插入的特殊条带。整数扣减量取
$$
 E=\operatorname{pad}(\mathrm{rc})_{\rm hi}
    +K_0\operatorname{pad}(\mathrm{spec})_{\rm hi}.
$$
`RWMiddleLoss.lean` 给出这两项实际体积之和乘 $S$ 不超过 $EW$ 的证明。

## 4　分位格、交叉判据及位串

`_rw_narrow_hints.csv` 的后三列是十六进制自然数。给定一侧的总人数区间 $[p_l,p_u]$ 和正箱数 $N$，先取 $\lfloor i p_u/N\rfloor$ 为边界，再在 $p_l$ 严格落入某格内部时多切一次。每侧可有 $N+1$ 格，按实际生成顺序从零编号。

| 列 | 每个条目所占位数 | 含义 |
|---|---|---|
| `low`、`high` | 每格 40 位 | 原长下界、上界各 11 位，目标下界、上界各 9 位，偏移分别为 0、11、22、31 |
| `caps` | 每个正长度 9 位 | 长度 $d$ 的深度上界 $k_d$ 从第 $9(d-1)$ 位开始 |

编号零对应最低有效位。`RWHints.lean` 根据总人数重新计算每格左右端点，逐格解码并调用 `checkChart`。对于格 $[x,y)$ 和候选长度范围 $[a,b]$，左端检查严格小于 $a$ 的人数上界不超过 $x$，右端检查至多 $b$ 的人数下界至少为 $y$。已证的空前缀和饱和前缀可以直接代替相应检查。高部原长上端的 $3h+1$ 表示无穷尾，语义上用真实上限 $q+1$。若上界求和需要计入这样的格，有限上界分支必须拒绝。低部禁止使用这一标记。

对任意格，记原长和目标区间为 $[a,b]$、$[c,e]$，宽度为 $w=y-x$。低部缺长范围为 $[(c-b)_+,(e-a)_+]$，高部容量范围为 $[(a-e)_+,(b-c)_+]$。表中低部逐格检查 $b+8\le J$、$d_0\le(c-b)_+$、$(e-a)_+\le d_1$，高部检查 $c\ge J$。`RWCells.lean` 把真实人数坐标乘以 $S$，把表内坐标乘以 $W$，再对分位格、原长区间、目标区间取三重交集。固定一对长度后，各格交宽之和恰等于实际配对人数乘 $S$。所以一个对象跨越格界时既不会多计，也不会遗漏。

对给定的正需求长 $d$，把 $y\le p_l$ 的格称为完整格。所有体积均以 $W/S$ 为单位。用以下四种体积界和补段的两个前缀作检查。

| 量 | 计入的格 | 每格贡献 |
|---|---|---|
| $D_-(d)$ | 低部完整格，$(e-a)_+<d$ | $w(c-b)_+$ |
| $D_+(d)$ | 低部，$(c-b)_+\le d$ | $w(e-a)_+$ |
| $S_+(x)$ | 高部，$a<x$ | $w(b-c)_+$ |
| $S_-(k)$ | 高部完整格，$e\le k$ | $w(a-e)_+$ |

补段人数区间记为 $A_i$。取 $k=k_d$、$x=k+d+8$。要求
$$
 J+d_0-1\le k\le h+1,\quad x\le K_0,\quad x\le J+C_d.
$$
若存在 $a<x$ 的高部格，核实所有这些格的原长上端有限，并检查
$$
 S_+(x)+E\le D_-(d)+\sum_{1\le i<d} i(A_i)_{\rm lo}.
$$
若存在 $e>k$ 的高部格，则检查
$$
 D_+(d)+\sum_{1\le i\le d} i(A_i)_{\rm hi}\le S_-(k).
$$
两个空分支独立处理。第一式排除过短的供给原长，第二式排除起始位置过深的普通供给。专用剩余条带和周期条带已由长度条件覆盖。对于同一 $(d,p)$ 切分，任意重配的前后段端点秩差至少为 $x-k-d+1=9$。接回低部主段时，$b+8\le J$ 与高部起始深度至少 $J$ 同样保证秩差九。

候选位串与 Lean 内部的费用打包分开核验。`RWDigits.lean` 用基数 $B_*=2^{64}$ 存放非负费用多项式 $V=\sum_i v_i B_*^i$。只有检查 $\sum_i v_i<B_*-1$ 后，才能把
$$
 (V\bmod B_*^k)\bmod(B_*-1)
$$
当作 $\sum_{i<k}v_i$。这给出无进位的严格前缀读取。四张费用表和两张补段表分别使用该引理。预留调整表的快速查询另有 `RWFastAdjust.lean` 的无条件等价证明。

## 5　内核检查和结论的连接

`MIRange.lean` 中 `Certified.active` 的两项数据是 `admissible` 和 `precise` 的真值证明。`precise` 与 `IMNarrowSound.lean` 中 `brief` 可由定义化简到同一表达式。对任一通过的非空叶，`brief_leaf` 从这两项证明取得 `Meets`。空叶用 `empty_leaf`，相邻叶用 `join`。`MISound.lean` 中的 `Certified.sound` 逐项处理这三个构造，`confirm_whole` 把两种方式的 `Confirm` 送到 `Whole`。`solved` 再通过 `all_of_whole` 将区间结论应用于真实参数和任给的中央包含匹配。

在非空分支内，`Processed.Sound.hinted_central` 依次调用分位格双重计数、普通矩阵的累计体积判据、预留批次、实际切段和两轮重接，最终由 `Tickets.wired` 完成几何匹配及中央拼合。检查时可沿 `RWHints.lean`、`RWMiddleTests.lean`、`RWGridFlow.lean`、`RWEnvelope.lean`、`RWConclude.lean`、`RWAssembly.lean` 和 `OXTemplate.lean` 追踪这条依赖链。每个参数叶均需自己的内核证明，单独运行 Python 成功或只检查个别高度不足以验收整个区间。
