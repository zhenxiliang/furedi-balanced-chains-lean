# 布尔格的全维均衡最少链分拆

**GPT、甄喜亮、胡涵**　·　研究预印本　·　2026 年 12 月 14 日　·　[English](README.en.md)

[论文 PDF](paper/chains.pdf)　·　[LaTeX 源稿](paper/chains.tex)　·　[Lean 主定理](lean/Furedi.lean)　·　[原题与定理对照](STATEMENT.md)　·　[复现指南](reviews/fresh/README.md)

**商业使用须事先取得授权。** [申请商业授权](COMMERCIAL.md)　·　[非商业使用条款](LICENSE)

把一个有限集合的所有子集排成若干条链，每条链中，后一个集合必须严格包含前一个。**如果链的条数已经减到最少，还能让最长链和最短链相差至多一个集合吗？**

这是 Zoltán Füredi 在 [1985 年 Oberwolfach 会议上提出的问题](https://oda.mfo.de/bitstream/handle/mfo/940/full-text.pdf?sequence=1&isAllowed=y#page=21)。本文证明，对任意大小的有限集合，答案都是肯定的。每个子集恰好出现一次，每条链的长度都等于平均长度向下或向上取整的结果。

## 从三个元素看起

集合 {1, 2, 3} 有 8 个子集。三个单元素集合彼此都不包含，因此至少需要 3 条链。下表的两种分法都达到了这个下界。

| 链 | 仅要求链数最少 | 同时要求链长均衡 |
| :---: | --- | --- |
| 1 | ∅ ⊂ {1} ⊂ {1, 2} ⊂ **{1, 2, 3}** | ∅ ⊂ {1} ⊂ {1, 2} |
| 2 | {2} ⊂ {2, 3} | {2} ⊂ {2, 3} ⊂ **{1, 2, 3}** |
| 3 | {3} ⊂ {1, 3} | {3} ⊂ {1, 3} |
| **链长** | **4、2、2** | **3、3、2** |

把全集从第一条链移到第二条链末尾，就能把长短差从 2 降到 1。这个操作可行，因为全集包含第二条链上的每个集合。一般情况下，从长链中取出的集合可能与短链中的某个集合互不包含，不能直接移过去。

## 为什么这个结论有意义

**链数和链长受到不同的限制。** 含有相同个数元素的不同子集不能放在同一条链上。中间一层的子集最多，决定了链数的下界。链数确定后，子集总数能否被链数整除，又决定了长短差最小可能是 0 还是 1。定理说明，集合之间的包含关系允许这两个下界同时达到。

[Sudakov、Tomon 和 Wagner 的定理 1](https://people.math.ethz.ch/~sudakovb/uniform-chain-decompositions.pdf#page=2)给出了渐近结果。随着维数增大，除占比趋于零的例外链外，其余链的长度都接近平均值。本文的结论适用于**每个维数、每一条链**，允许的长度精确到相邻的两个整数。

## 主定理

记 $B_n$ 为一个 $n$ 元集的所有子集按包含关系组成的布尔格。链长按链中的集合数计算，相邻集合的大小可以相差超过一。令 $W$ 为中间层的大小，将子集总数除以 $W$，记商为 $k$，余数为 $r$。

```math
W=\binom{n}{\lfloor n/2\rfloor}, \qquad 2^n=kW+r, \qquad 0\le r<W.
```

对每个非负整数 $n$，都存在一个恰含 $W$ 条非空链的分拆。其中 **$r$ 条链长为 $k+1$，其余 $W-r$ 条链长为 $k$**。例如 $n=5$ 时，32 个子集分成 10 条链，恰有 2 条长为 4，8 条长为 3。

**指定中间两层的配对。** 当 $n=2m+1\ge 53$ 时，还可以预先将每个 $m$ 元子集与包含它的一个 $m+1$ 元子集一一配对。无论给定哪一种这样的配对，都能让每一对出现在同一条链上，同时保持链数最少、链长均衡。

[Griggs 的一般问题](https://math.mit.edu/~rstan/papers/taor.pdf#page=5)允许指定满足主序条件的任意链长表。这里处理的是链数最少且长度均衡的情形。

## 证明思路

奇数维时，把布尔格从中间分成上下两半。即使上下两半各自均衡，两条较长的半链拼在一起，仍可能超过允许的长度。证明先把外层的链切成整数长度的段，用分数匹配把这些段接到内层。对于某些成对的半链，构造会暂时保留一个可以分给任一方的集合。等中间两层的配对确定后，再决定这个集合的归属，从而控制拼接后的总长度。

从奇数维到下一偶数维，只需复制一次分拆。第一份保留原集合，第二份在每个集合中加入新元素。子集总数和中间层大小都加倍，链长保持不变。零维只有空集，单独构成一条链。

| 数学结论 | 证明入口 |
| --- | --- |
| 全维分拆、最少链数与精确链长 | [`Furedi.furedi`、`Furedi.optimal`](lean/Furedi.lean) |
| 按给定顺序排列长短链、保留指定配对 | [`Furedi.labeled`、`Furedi.extend_every_matching`](lean/Furedi.lean) |
| 用无序链族独立表述原题 | [`Verify26.confirm`](reviews/source/Statement26.lean) |
| 0 至 52 维的证书与奇偶维转换 | [数据来源](finite/README.md) · [GFiniteAll](lean/GFiniteAll.lean) |
| 53 至 4201 的奇数维 | [53 至 119](SHORT.md) · [121 至 4201](FT_COMPACT.md) · [XAComplete](lean/XAComplete.lean) |
| 从 4203 起的奇数维 | [整数构造](INTEGER_BOOK.md) · [区间覆盖](INTERVAL_LEAN.md) · [FullAssemble](lean/FullAssemble.lean) |

另一个[关于链数的定理](lean/Furedi320.lean)表明，当 $n\ge 2^{320}$ 时，从 $W$ 到 $2^n$ 之间的每一个整数都可以作为均衡分拆的链数。这个维数限制仅用于允许任意链数的推广。

## 复现与引用

**2026 年 12 月 14 日核验更新**　[数学源码清单](CODE.sha256)保持不变。

- [无库对象缓存的重建](reviews/source/README.md)从源码编译了 931 个项目模块和 2,016 个外部库模块。两次构建的这些对象逐文件哈希一致。
- [官方 Lean 4.36.0 构建](reviews/lean436/README.md)在新的项目目录中通过。随附迁移差异和重建命令，保留原版工具链锁。
- [Nanoda 的检查记录](reviews/external/README.md)显示，从 4.19 修复版导出的 64,821 个声明均通过检查。这一数字包括依赖声明。

使用 Python 3.9 以上版本和 Git，在仓库根目录核对原始记录和新增证据、重建新版输入、重新生成 545 个数据模块并复算论文中的数值估计。

```sh
python3 -B -I scripts/verify_snapshot.py
python3 -B -I scripts/verify_evidence.py
python3 -B -I scripts/reproduce.py
python3 -B -I reviews/article/replay.py
```

上述命令不运行 Lean。原版构建使用回补[上游修复 #8060](https://github.com/leanprover/lean4/pull/8060)的 Lean 4.19.0。另行进行的全量空内核重放尚无完整通过记录。详见[编译与命题核验](reviews/fresh/README.md)、[论文修订记录](reviews/article/README.md)和[排版说明](paper/README.md)。

本文为预印本，尚未经独立同行评审。GPT 参与了推导、写作与形式化。0 至 52 维使用 [Robert Barritz 的整数证书数据](finite/README.md)，沿用 CC0 许可。原创代码采用 PolyForm Noncommercial 1.0.0，论文和原创文档采用 CC BY-NC 4.0。

[引用信息](CITATION.cff)　·　[署名与来源](NOTICE.md)　·　[许可](LICENSE)　·　[勘误与问题反馈](CONTRIBUTING.md)
