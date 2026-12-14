# 低维证书及第三方数据来源

[入口 GFiniteAll](../lean/GFiniteAll.lean) 证明 $0\le n\le52$ 的均衡最少链分拆。此段直接采用 Robert Barritz 的公开整数数据，以本项目编写的验证器重新形式化。这里不主张 0 至 52 维的优先权。53 至 120 维的另一套构造见 [SHORT.md](../SHORT.md)。

| 模块 | 作用 |
| --- | --- |
| [GFinite](../lean/GFinite.lean) | 定义 `Nu`、`BalancedMin`，证明任意分拆沿一个新坐标复制两份。由帕斯卡恒等式，奇数维升到下一偶数维时宽度、体积和长链数同时加倍 |
| [GFiniteCert](../lean/GFiniteCert.lean) 和 [GFiniteSmall](../lean/GFiniteSmall.lean) | 维数 0、1、3、5、7 逐链检查掩码。按位或证明覆盖，行长总数等于体积保证没有重复 |
| [GFiniteHall](../lean/GFiniteHall.lean) | 对任意有限关系按自同构轨道分组。对一个可达组对，两端度数各自恒定。双计数得到邻域比例不减，再按运输量求和得到实际顶点的 Hall 不等式 |
| [GFiniteBlock](../lean/GFiniteBlock.lean) | 按坐标块内元素数编码，每一类都是轨道。逐位比较给出可比见证 |
| [GFinitePath](../lean/GFinitePath.lean) 和 [GFiniteStep](../lean/GFiniteStep.lean) | 加入每链一个虚拟断点，把匹配看作放大后集合的置换。实顶点间的边严格递增，因而每条链都从某个断点出发并在下一个断点终止。局部区间不等式保证长度。最后按长短重新编号 |
| [GFiniteDigit](../lean/GFiniteDigit.lean)、[GFiniteVerify](../lean/GFiniteVerify.lean)、[GFinitePiece](../lean/GFinitePiece.lean) | 以无进位整数等式逐类检验两个方向的总量，分片验证大表 |
## 可复核的数学条件

设各块大小为 $g_0,\ldots,g_{b-1}$，总和为 $n$。每个子集按各块取数 $x_j$ 分组，每个组的基数为 $\prod_j\binom{g_j}{x_j}$。取任意正链数 $m$，将 $m$ 个虚拟断点视为一个组。寻找非负整数运输，使每组的出入总量都等于组的基数。实组之间只准由 $x$ 到 $y$，其中各个 $x_j\le y_j$ 且 $x\ne y$，不准断点接断点。

在每个实组给出包含所有可能前缀长度的区间 $[L_x,U_x]$。运输的正支撑满足下列三项即可。

- 断点到 $x$ 时有 $L_x\le1\le U_x$。
- $x$ 到 $y$ 时有 $L_y\le L_x+1$ 且 $U_x+1\le U_y$。
- $x$ 到断点时有 $k\le L_x$ 且 $U_x\le k+1$，其中 $k=\lfloor 2^n/m\rfloor$。

[通用定理](../lean/GFiniteStep.lean) `Furedi.Transport.Block.partition` 从上述条件得出均衡分拆，维数、坐标块数和链数均可变。实例取 $m=W$。这项证明把整个格上的边一起取整。构造整数表时可以使用下半格、互补和中心运输，Lean 只依赖最终全格表。

令 $c(x)=1+\sum_j x_j\prod_{i<j}(g_i+1)$，并给断点组编号 0。令 $B=2^{n+2}$。若弧 $e$ 从 $s_e$ 到 $t_e$，权重 $w_e$，则分别检查

$$
\sum_e w_e B^{s_e}=\sum_e w_e B^{t_e}
=m+B\prod_j\big(1+B^{\prod_{i<j}(g_i+1)}\big)^{g_j}.
$$

验证器还检查 $2^n+m<B$ 和 $\sum_e w_e<B$。于是每一位都没有进位，取商和余数能精确恢复该组的入流或出流。即使一条边被分成多条同向记录也成立。每条记录在 Lean 里写作一个自然数 $s_e+2^{16}t_e+2^{32}w_e$。两端编号各占 16 位，权重位数不限。每个前缀界使用 4 位。超出这个打包格式的实例仍可直接使用通用定理。

## 数据出处及变换

采用 Robert Barritz 的 [Uniform minimum chain partitions of Boolean lattices through dimension 52，第三版](https://doi.org/10.5281/zenodo.25129879) 所附原始整数证书。Zenodo 记录的许可为 CC0 1.0。顶层 `LICENSE.md` 明确覆盖第三版的原创证书数据，保留第三方权利。内嵌第二版的 `LICENSE.md` 和 `through48/LICENSE.md` 也将原始证书数据置于 CC0 1.0 下。这里未导入其 Lean 证明、检查器代码或其他审查包。第三版已经包含至 52 维的 Lean 证明，本项目的验证器独立编写。关于较高维数不作首创性判断。

- 使用[第三版支持包](https://zenodo.org/records/25129879/files/Uniform_minimum_chain_partitions_of_Boolean_lattices_through_dimension_52_V3_Support.zip?download=1)的 SHA-256 为 `696592b06a6e626ab2c0482e0000e422f230cebf133f40eec79624c131d09e1f`。
- 内层 `baseline/Furedi_Through_50_V2_Support.zip` 的 SHA-256 为 `0bc757cb8a1cf8a04632e7569ad6e8e936d829e6f9bcfa6ba754ff16e5f68c53`。0、1、3、5、7 维取 `through48/certificates/chains_*.json`。9 至 47 的奇数维取 `through48/certificates/quotient_*.json` 的下半部运输，49 维取 `lift/certificate/candidate.json` 和 `lift/certificate/inputs/geometry.json`。
- 第三版 `n51/FINAL_FULL_WITNESS.json` 的 SHA-256 为 `a573f8cdf0829348ce2fade7e392b5e6ea0ec7676561aa88d20f75919d9df793`。其中七组坐标大小为 $3,1,2,2,1,1,41$。

保留各版本中的 [V3](LICENSE-V3.md)、[V2](LICENSE-V2.md) 和 [through48](LICENSE-V1.md) 许可信息。小表数据中的所有相应第三方内容仍适用原先的 [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/)。包内没有上游的审稿文件、工具链、Lean 项目或完整支持包。

[转换程序](flow.py) 与[逐链程序](generate.py)只需上述支持包内 28 个 JSON 文件的部分字段。将这些字段、各自的上游路径与原始成员的 SHA-256 一并存于 [Barritz-data.json.gz](Barritz-data.json.gz)。解压后规范化 JSON 的 SHA-256 为 `3fd59f11e538fe57e1d13adfc1ca3d20077b688909dc2fb100dc6a3eabf44345`。使用从下半部取得的表时，程序先取反向互补副本，重新计算中心运输，再从严格递增有向图推算最短和最长前缀。最终证明直接检查整格运输表。

## 重建

在仓库根目录运行以下命令。第一条命令离线复算，第二条另用原第三版 ZIP 检查所取字段。两条命令都只在临时目录中生成文件，逐字节比较八份数据源码。

```sh
python3 -B -I finite/replay.py
python3 -B -I finite/replay.py /path/to/Uniform_minimum_chain_partitions_of_Boolean_lattices_through_dimension_52_V3_Support.zip
```

这些计算用于数据溯源。Lean 编译直接使用仓库内已经展开的源文件，不需要原 ZIP 或 Python。
