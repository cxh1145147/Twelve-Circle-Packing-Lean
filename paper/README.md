# Manuscripts / 论文

| Version / 版本 | Manuscript / 正文 | Editable source / 可编辑源稿 |
|---|---|---|
| English reviewed edition | [PDF](paper_EN.pdf) | [Markdown](source/paper_EN.md), [LaTeX](latex/paper_EN.tex) |
| 中文校订投稿稿 | [PDF](paper_CN.pdf) | [Word](source/paper_CN.docx)、[Markdown](source/paper_CN.md)、[LaTeX](latex/paper_CN.tex) |

Both manuscripts describe the same result. These are manuscript versions, not journal-published editions. The PDFs are the original reviewed English and Chinese typeset editions. The LaTeX files reproduce their text and formulas from the editable sources; pagination and layout differ. The Chinese submission draft retains unfilled author and affiliation fields. Figure assets are in [source/figures/](source/figures/).

中英文稿是同一项工作。PDF 保留原校订版排版。LaTeX 源稿从配套可编辑稿生成，正文和公式相同，页码与版式可以不同。中文投稿稿仍保留待填写的作者和单位栏。

## Build / 编译

From the repository root, run the following with XeLaTeX from a TeX Live installation that includes the Chinese language packages (including xeCJK and Fandol):

```sh
cd paper/latex
xelatex paper_EN.tex
xelatex paper_EN.tex
xelatex paper_CN.tex
xelatex paper_CN.tex
```

Both source files were compiled successfully with Tectonic 0.17.0.

The manuscript appendices refer to the original referee bundle. For the GitHub edition, clone this repository instead and use the [reproduction instructions in the root README](../README.md#reproduce). The public proof snapshot predates the manuscript release and is available at commit [eb5418a](https://github.com/cxh1145147/Twelve-Circle-Packing-Lean/tree/eb5418aee6f1305eb01e08ac3fae0d735d63e3cc).

论文附录提到原审稿 bundle。使用 GitHub 版时直接克隆本仓库，按[仓库首页的说明](../README.md#reproduce)运行复核程序；正文发布前的公开证明快照固定在上述提交。
