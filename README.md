# 布尔格的全维均衡最少链分拆

**GPT、甄喜亮、胡涵**　·　2026 年 12 月 14 日　·　附 Lean 证明的研究稿　·　[English](README.en.md)

[中文论文（PDF）](paper/chains.pdf) · [LaTeX 源文件](paper/chains.tex) · [主定理](lean/Furedi.lean) · [原题逐项对照](STATEMENT.md) · [手稿复审与修订](reviews/article/README.md) · [许可](LICENSE)

> **内部复核稿**　[两人如何复核](CONTRIBUTING.md)　·　[引用信息](CITATION.cff)　·　[署名与来源](NOTICE.md)
>
> 尚未经独立人类同行评审。复核记录只覆盖所列命题和文件，未核定全球优先权。

## 解决的问题

1985 年，Zoltán Füredi 在 [Oberwolfach 会议报告第 21 页](https://oda.mfo.de/bitstream/handle/mfo/940/full-text.pdf?sequence=1&isAllowed=y#page=21)提出，能否把一个 $n$ 元集的全部子集分成最少数目的链，同时使任两条链相差至多一个点。链按集合包含关系排序，允许跳过秩。[Sudakov、Tomon 与 Wagner 的猜想 1](https://people.math.ethz.ch/~sudakovb/uniform-chain-decompositions.pdf#page=2)给出等价的向下、向上取整表述。此前的渐近结果允许一小部分例外链。

**本稿给出覆盖全部维数的证明，现交由两位维护者复核。** 令
$$
 W=\binom{n}{\lfloor n/2\rfloor},\qquad 2^n=kW+r,\qquad 0\le r<W.
$$
对每个 $n\ge0$，恰有 $W$ 条非空链可分拆整个布尔格。其中恰有 $r$ 条长 $k+1$，其余均长 $k$。这是链数和长短差的同时最优值。任何覆盖至少需要 $W$ 条链，因为同一条链至多包含一个中层集合。若 $r\ne0$，整数长度不可能全部相等。

**附加结论。** 对奇维 $n=2m+1\ge53$，先任给从第 $m$ 秩到第 $m+1$ 秩的包含完美匹配，仍能把每对指定点放在同一条链上，且保持上述均衡长度。这里没有再指定哪些中央点须落在长链上。

例如 $n=5$ 时 $W=10$，共有 32 个子集。结论给出两条四点链和八条三点链，且没有重复或遗漏。零维的分拆含一条链，链中只有空集。

## 形式命题

| 定理 | 精确含义 |
| --- | --- |
| `Furedi.furedi` | 只给维数，输出按商余数排序的链族、非空性、两两可比性、逐点唯一归属、准确长度和均衡性。 |
| `Furedi.optimal` | 同时给出存在性和任意覆盖的链数下界，比较族可重叠。 |
| `Furedi.labeled` | 对恰有 $W$ 项、和为 $2^n$、差至多一的指定长度表，按给定次序实现。 |
| `Furedi.extend_every_matching` | 在 $n\ge53$ 的奇维中，按事先给定的任意中央包含匹配构造。 |
| `Verify26.confirm` | 用由链组成的有限集重新陈述，无行号或项目内部定义。 |

[一般 Griggs 猜想](https://math.mit.edu/~rstan/papers/taor.pdf#page=5)问的是所有满足主序约束的指定长度表。表中的 `labeled` 仍要求均衡及最少链数。此前的独立定理 [Furedi320](lean/Furedi320.lean) 还在 $n\ge2^{320}$ 下实现每个可行链数的均衡表。全维主结论没有维数门槛。

## 证明的关键

以奇数维为主。沿新增坐标复制一份奇数维分拆，体积和宽度都翻倍，给出下一偶数维。对每个半格，先按外带原链长度分配整数切段模板。内带的显式分数匹配吸收各段代表，同一秩中的负相关估计保证全部接合同时可行。两个半格的可交换点在给定中央匹配后再决定归属，因而能避免把两条不合适的半链接在一起。

| 区段 | 数值输入和数学引理 | 合并入口 |
| --- | --- | --- |
| $0\le n\le52$ | [显式链、轨道运输与数据来源](finite/README.md) | [GFiniteAll](lean/GFiniteAll.lean) |
| 53 至 119 的奇维 | [34 份库存与空项放置](SHORT.md)，[局部误差](lean/XAMetric.lean) | [XAComplete](lean/XAComplete.lean) |
| 121 至 4201 的奇维 | [2041 份整数模板，含 117 个移动组](FT_COMPACT.md) | [FTComplete](lean/FTComplete.lean) |
| $n\ge4203$ 的奇维，$40\le h<400$ | [4109 个整数区间](INTERVAL_LEAN.md) | [MIAll](lean/MIAll.lean) |
| $400\le h<10000$ | 21 组高度与余量区间 | [PBlocks](lean/PBlocks.lean) |
| $h\ge10000$ | 统一秩宽、转折和体积估计 | [DWHigh](lean/DWHigh.lean) |

这里 $h=\lfloor2^{n-1}/W\rfloor$。[有理夹逼](lean/DWBounds.lean)和[参数证明](lean/DWSize.lean)保证后三段没有缺口。它们共享[整数装配与严格前缀的推导](INTEGER_BOOK.md)。[总入口](lean/Furedi.lean)用 `all_checks` 显式提供 [FullStrips](lean/FullStrips.lean) 的两个参数条件。因此无需假设证书总是存在。

## 复现数据与手稿

下列命令在仓库根目录运行。使用 Python 3.9 以上版本并保留断言。全部数学证明都直接使用发布的 Lean 源文件。复算脚本不需要外部求解器。

```sh
python3 -B -I scripts/verify_snapshot.py
python3 -B -I scripts/reproduce.py
python3 -B -I reviews/article/replay.py
```

第一条核对源码与归档编译记录。第二条在临时目录重新生成 545 份证书和合并模块，并与已发布文件逐字节比较。第三条运行论文审查中的独立复算，以及秩宽与分位表的另两份算术复核。详见[生成记录](reviews/reproduce.log)及[审稿复跑说明](reviews/article/README.md)。低维原始数据来自 [Robert Barritz 的第三版支持包](https://doi.org/10.5281/zenodo.25129879)，原 CC0 数据沿用 CC0。手稿重排见[排版说明](paper/README.md)。

## 复核状态

[复验指南与记录](reviews/fresh/README.md)列出已核对的 931 个编译模块、12 项命题比较、64 个故意改错的命题及其拒绝记录。归档使用带[上游修复 #8060](https://github.com/leanprover/lean4/commit/57915af218086affceebcb9135811df05e5af083) 的 Lean 4.19.0。仅安装版本锁指向的发行版无法复现同一个检查器。独立的全量内核重放尚未取得完整通过记录。
