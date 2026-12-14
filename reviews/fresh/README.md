# 全维分拆的复验记录

本次复核以 [CODE.sha256](../../CODE.sha256) 标识的数学源码为准。论文修订记录在[手稿审查目录](../article/README.md)。本页只记录已经取得输出的检查。独立重编及题面检查由 AI 辅助完成，尚无独立人类同行评审结论。

| 核验范围 | 证据 | 能得到的结论 |
| --- | --- | --- |
| 项目编译 | [顺序](Build.txt) · [编译记录](replay.json) · [对象摘要](OBJECTS.sha256) | 从空项目产物目录编译 931 个模块，允许使用外部库。复核时逐一核对了原构建的 931 份源文件和对象摘要。 |
| 主定理 | [入口](../../lean/Furedi.lean) · [无序链族](../source/Statement26.lean) · [本次输出](Statement26.log) | 在已核对的依赖上重编主入口，重新检查无序链集表述。对每个自然数维数都有结论，不要求外部证书作为前提。 |
| 题面 | [独立定义](Statements.lean) · [桥接](Bridges.lean) · [故意改错的命题](Faults.lean) · [比较程序](TypeCheck.lean) · [输出](TypeCheck.txt) | 复跑结果与记录逐字节相同。12 项命题匹配，64 处改错被拒绝，维数 0 至 4202 的 4,203 条分支均通过。高维由一般性证明覆盖。 |
| 证明依赖 | [审计程序](../../lean/ProofAudit.lean) · [复跑输出](ProofAudit.log) · [五个主命题摘录](closures.txt) | 本次复跑与归档一致，覆盖 930 个数学模块的 31,134 个定理条目，包含私有辅助声明。所列主命题传递依赖的公理为 `propext`、`Quot.sound`、`Classical.choice`。 |
| 数值证书 | [本次复算](reproduction.log) · [低维来源](../../finite/README.md) | 重新生成 545 个数据模块并比对字节，复跑八项手稿检查及两份算术检查。核对了低维支持包的本地原始归档摘要。 |

另有三组[全源码编译](../source/README.md)、[官方新版移植](../lean436/README.md)和[导出证明项核验](../external/README.md)的记录。前两者检验可编译性与一致性，后者由外部程序核查导出的证明项。

**未完成的额外核验**　独立的全量内核重放曾中断，当前快照不声称已经通过。文件名 `replay.json` 沿用原构建记录的名字，记录了编译器输出和依赖。对这一文件做哈希检查不能代替内核重放。未收录不完整的重放日志。

## 离线复验

在仓库根目录使用 Python 3.9 或更高版本和标准库。总清单覆盖本次复核使用的源文件、文稿与证据。GitHub Actions 可手动运行，亦在涉及证明材料的合并请求中运行以下三项 Python 检查。

```sh
shasum -a 256 -c SHA256SUMS
python3 -B -I scripts/verify_snapshot.py
python3 -B -I scripts/reproduce.py
python3 -B -I reviews/article/replay.py
```

在 Linux 上可以使用 `sha256sum -c SHA256SUMS`。归档外部依赖、主机和编译参数均可能影响二进制摘要。可选的 `--objects` 参数只用于比对原构建目录。

## 用 Lean 复验

归档编译器以 [Lean 4.19.0](https://github.com/leanprover/lean4/tree/6caaee842e9495688c1567e78c0e68dbb96942aa) 为基础，回补了 [#8060 的 Nat.pow 修复](https://github.com/leanprover/lean4/commit/57915af218086affceebcb9135811df05e5af083)。[构建记录](backport.json)保留了源文件与二进制摘要。仓库不分发定制编译器。仅使用 `lean-toolchain` 自动安装的版本不包含此回补。复核者应在已经应用该修复的工具链环境中运行，先确认 Lake 调用的实际检查器及版本，并保留 [Mathlib 版本锁](../../lean/lake-manifest.json)。

从仓库根目录进入 `lean`，在无项目缓存的新副本中运行下列命令。首次获取第三方依赖需要网络。最后两步直接复核论文入口的等价陈述与依赖。

```sh
cd lean
lake env lean --version
lake build
lake env lean -t0 -s65536 ../reviews/source/Statement26.lean
lake env lean -t0 -s65536 ProofAudit.lean
```

若已完成上述构建，可在同一个 `lean` 目录中运行下列命令，重新将手写规格与主定理逐项比较。不同机器上的逐字输出可能有差异，检查返回码及最后一行 `PASS`。程序对定义等价的表达式也接受，因此部分条目显示 `alphaEqual=false`。

```sh
lake env sh ../reviews/fresh/check_types.sh
```
