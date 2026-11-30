# Twelve-Circle-Packing-Lean

Lean 4 formalization and exact arithmetic certificates for six-point strips in twelve-point configurations in a square.

本仓库提供十二点六点条带问题的 Lean 形式化、精确算术证书和复现程序。中英文论文及其源稿见 [paper/](paper/README.md)。

## Paper / 论文

- English ([PDF](paper/paper_EN.pdf), [Markdown](paper/source/paper_EN.md), [LaTeX](paper/latex/paper_EN.tex)).
- 中文 ([PDF](paper/paper_CN.pdf), [Word](paper/source/paper_CN.docx), [Markdown](paper/source/paper_CN.md), [LaTeX](paper/latex/paper_CN.tex)).

See [paper/README.md](paper/README.md) for version notes and build commands.

## Results

Twelve points lie in the closed square $[0,15]^2$ and have pairwise squared distances at least $34$. If all nine $5\times5$ grid cells are nonempty and every row and column contains four points, six points lie in a horizontal or vertical closed strip of width $5$. Without the cell-population assumptions, the formalization first obtains a closed strip of width at most $5+1/6000$, then derives the known optimal radius and uniqueness up to square symmetries and relabeling for twelve congruent disks.

| Result | Lean source and declaration |
|---|---|
| Nonempty-cell branch, width 5 | [TwelveSevenNonempty.lean](PackingResearch/TwelveSevenNonempty.lean), `PackingResearch.Twelve.BottomGrid.nonempty_four_force_five` |
| Five-point row or column | [TwelveFiveHandReduction.lean](PackingResearch/TwelveFiveHandReduction.lean), `PackingResearch.Twelve.five_grid_lines_force_strip` |
| Empty-cell branch | [TwelveEmptyFour.lean](PackingResearch/TwelveEmptyFour.lean), `PackingResearch.Twelve.BottomGrid.empty_four_force_strip` |
| Global strip, optimal radius and uniqueness | [TwelveStripFinal.lean](PackingResearch/TwelveStripFinal.lean), `closed_strip_claim_hand`, `twelve_optimal_from_hand` and `twelve_unique_from_hand` in `PackingResearch.Twelve.StripResearch` |

The independent integer replay uses scale $H=1000$. Lean uses local geometric proofs and, for A3, A4 and B1, five alternative certificate tables at scale $H=120000$ with different splits. The two routes establish the same strip theorem. The Lean audit does not validate the $H=1000$ recurrence row by row. The final theorem's actual import list is recorded in [evidence/axiom_audit.log](evidence/axiom_audit.log); its proof does not depend on the older global certificate trees preserved in the project.

The twelve-disk optimum and uniqueness are classical; see R. Peikert, [*Dichteste Packungen von gleichen Kreisen in einem Quadrat*](https://doi.org/10.5169/seals-45416), §6. This artifact gives a proof route through explicit six-point localization.

## Reproduce

Use Python 3.10+, Git and [elan](https://github.com/leanprover/elan) with `lake` on PATH. The toolchain is Lean 4.24.0. The checked-in `lake-manifest.json` pins mathlib v4.24.0 and all transitive Lean dependencies. The first toolchain and dependency downloads require network access. From the repository root:

```sh
lake exe cache get  # Optional: fetch matching mathlib build artifacts
python verify_all.py
```

This runs both standalone arithmetic replays and all eight Lean acceptance commands. The Lean suite refreshes the local logs in `runs/lean-acceptance/`. The two arithmetic checks use only the Python standard library and can also be run separately:

```sh
python -B verify/verify_n12_seven.py
python -B verify/verify_n12_bottom.py
```

The first checks eight branch endpoints, the eighth representative's subsquares, the orbit counts, and equality witnesses. To print the bound updates for the right B1 branch, append `B1R --trace` to the first command. The second replays the exact bottom-row certificates for 195 representatives (247 closed leaves, 18,894 rows).

- `PackingResearch/`: Lean proof sources and the finite tables used by Lean.
- `verify/`: standalone Python replays.
- `evidence/`: exact bottom-row data, axiom audit files and reference build logs. The accepted batch archive contains Lean sources and a checksum; the validation suite compares the relevant sources with the checkout before running Lean.
- `paper/`: English and Chinese manuscript PDFs, editable sources, and figure assets.

## License and citation

The original Lean sources, Python verifiers, and accompanying certificate data in this repository are available under the [MIT License](LICENSE). Dependencies retain their own licenses. This software license does not apply to the manuscript files under `paper/`.

To cite this proof artifact, use [CITATION.cff](CITATION.cff) and record the commit you used.
