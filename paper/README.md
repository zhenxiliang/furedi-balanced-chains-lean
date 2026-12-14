# 论文排版

正文在 [chains.tex](chains.tex)，最终版为 [chains.pdf](chains.pdf)。采用 A4、单栏、双语题名、中文摘要和关键词。中文正文用宋体，标题用黑体，西文用 Times New Roman，公式用 newtxmath。运行页眉、页码与正文都嵌入字体。检验记录注明原始审稿用的版本，修订版保留公式号及节号。

需要重新排版时，准备 Tectonic 与 Python 的 pypdf、reportlab 包。在论文目录运行

```sh
python3 -B build.py /path/to/new-output.pdf
```

脚本在临时目录排版，不改 TeX 源文件。首轮运行 Tectonic 可能需要获取对应的 TeX 包。若缓存已齐全，可设 `CACHED=1`。无本机中文字体时 TeX 尝试用 Fandol，西文字体可用 TeX Gyre Termes。页眉用本机可嵌入的拉丁字体，或通过 `LATIN_REGULAR` 与 `LATIN_ITALIC` 分别指定本地 TTF 文件。字体版本和工具环境会影响分页。校对印刷版请以随附 PDF 为准。
