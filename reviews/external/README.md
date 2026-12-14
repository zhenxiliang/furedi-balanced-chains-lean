# 4.19 证明项的跨版本核验

[导出记录](export.log) · [配置](phase26.config) · [检查器及文件摘要](phase26.checks.json) · [Nanoda 输出](phase26.nanoda_bin.log)

本轮使用回补 #8060 的 4.19.0 构建对象，从导入根 `Furedi` 收集涵盖 930 个数学模块的 36,449 个安全条目。排除项目审计程序自身，再递归导出依赖。输出共 64,821 个声明，437,409,766 字节。[摘要](phase26.sha256)标识这份导出。此数包括库声明，不能据此计为独立数学定理数。

官方 Lean 4.36.0 发行版中的 `nanoda_bin` 读取这份证明项，程序返回 0，末行报告检查 64,821 个声明且无错误。配置只允许 `propext`、`Classical.choice` 和 `Quot.sound`。输出中另列出九个选定的定理类型。对原题的语义核查见[题面对照](../../STATEMENT.md)。另一项独立的空内核重放有自己的完成条件。

## Reproduction

Nanoda accepted the exported declarations, including their dependencies, under the three-axiom allowlist. The original proof-term export and compiled binaries are omitted. To recreate the export, use the patched Lean 4.19.0 checker, its matching C linker, the official 4.36.0 release, the pinned 4.19 package directory and the built project object directory. Set the variables below to the corresponding paths. The script replays the completed checks listed in the receipt.

```sh
out="$(mktemp -d)/terms"
python3 -B -I reviews/external/replay.py --lean "$LEAN" --leanc "$LEANC" --modern "$MODERN" \
  --packages "$PACKAGES" --obj "$OBJ" --output "$out"
```

The optional `--exact` flag also requires identical object and export digests. Platform differences can affect the bytes. The adapted exporter [Export.lean](export/Export.lean) is based on [lean4export](https://github.com/leanprover/lean4export/tree/5a53b634f6a3e21e55b4852337c4fcf0781ad1aa) and retains its [Apache 2.0 license](export/LICENSE). The selection logic is in [All.lean](export/All.lean).
