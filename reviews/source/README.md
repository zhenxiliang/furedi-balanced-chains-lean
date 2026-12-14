# 从锁定源码重建项目和外部 Lean 库

[构建记录](cleanlake.log) · [版本和数量](artifacts.json) · [项目对象](source.sha256) · [外部库对象](libraries.sha256) · [命题复核](bridge.log)

从锁文件中的九个 Git 提交检出源码，重新构建项目和依赖。起始工作目录无 Lean 对象文件。预置输入包括回补 [#8060](https://github.com/leanprover/lean4/commit/57915af218086affceebcb9135811df05e5af083) 的 Lean 4.19.0 工具链及 ProofWidgets 的配套 JavaScript 文件。标准库和编译器沿用工具链版本。

本轮在 923 个项目对象已落盘时中断。恢复后先核对工具链发行包、修复过的内核和标准库文件，再在同一工作目录完成余下部分。日志明确标出恢复位置。没有从另一工作目录复制项目对象。

最终生成 931 个项目对象和 2,016 个外部库对象，后者包括 1,782 个 Mathlib 对象。两份对象清单与[另一份构建记录](../fresh/replay.json)中的对应字段逐项一致。字节相等针对这两次同平台实验。另将[无行号的表述](Statement26.lean)交给本次环境核查，结果见 [bridge.log](bridge.log)。

## Reproduction

The initially empty source build resumed in place after an interruption. The pinned compiler and ProofWidgets JavaScript assets are prerequisites. All 931 project and 2,016 external object hashes match the separate build. The Python evidence check compares the manifests without invoking Lean.

To repeat the build, set `LEAN` to the patched Lean 4.19.0 binary, `PACKAGES` to the parent of the nine pinned Git checkouts, and `JS` to the matching ProofWidgets JavaScript directory. Use a new output path. The script verifies the pins, prepares separate checkouts, builds with Lake and checks the statement in the resulting environment.

```sh
out="$(mktemp -d)/source-build"
python3 -B -I reviews/source/rebuild.py --lean "$LEAN" --packages "$PACKAGES" --js "$JS" --output "$out"
```
