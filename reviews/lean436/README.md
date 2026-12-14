# 官方 Lean 4.36.0 交叉构建

[构建日志](build.log) · [工具链及摘要](build.json) · [新版输入](CODE.sha256) · [对象清单](objects.sha256) · [迁移差异](changes.patch) · [逐文件对照](migration.tsv)

本记录对应[公开的 4.19 源码版本](https://github.com/zhenxiliang/furedi-balanced-chains-lean/tree/14acd68a3239b489548560855bfb13bc79ec2078)。新版工作区使用 [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) 正式发行版和新版依赖锁。工作区起初没有项目构建缓存，使用已就绪的第三方依赖。日志末尾的 6,648 是 Lake 作业总数。

两版共有 930 个数学模块，711 个逐字节相同，219 个因库接口、记号或证明脚本适配而修改。新版另外使用 [Statement26.lean](../source/Statement26.lean) 作为 `Independent.lean`，代替原版专用的 `ProofAudit.lean`。新版共 931 个项目模块，构建通过，包含 `Furedi.furedi` 与 `Verify26.confirm`。原版独立依赖审计仍在[对应目录](../fresh/README.md)中。

## Reproduction

The official 4.36 release compiled the port with a fresh project build directory and prebuilt dependencies. The mathematical sources include 219 adapted files. The statement check uses a family of chains without row indices. The 4.19 source tree in this repository is left intact.

Run the following from the repository root. The first command recreates and hashes every input. Then use the pinned 4.36 toolchain to build, with network access for missing dependencies.

```sh
work="$(mktemp -d)/port"
python3 -B -I scripts/verify_evidence.py --prepare "$work"
cd "$work/lean"
lake env lean --version
LEAN_NUM_THREADS=2 lake --no-cache build
```

The Lake log and object inventory report this build only. The checks on exported terms from the earlier toolchain are recorded [separately](../external/README.md).
