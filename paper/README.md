# Preprint

`main.tex` is the preprint. `refs.bib` is its bibliography, and `inventory.tex` is its appendix
table, generated from the Lean environment.

## Build

With Tectonic (installed at `~/.local/opt/tectonic-0.17.0/`), which runs BibTeX automatically:

```sh
~/.local/opt/tectonic-0.17.0/tectonic -X compile main.tex --outdir build --keep-logs
```

With a standard TeX installation:

```sh
pdflatex main && bibtex main && pdflatex main && pdflatex main
```

The source is ASCII-only and uses standard packages (amsmath, amssymb, amsthm, booktabs,
longtable, enumitem, natbib, microtype, url, hyperref), so arXiv's TeX Live should build it
as-is. The Tectonic build is clean: no overfull boxes, font warnings, or undefined references.
The rendered PDF has not been visually inspected.

## Regenerate the appendix after changing the Lean code

From the repository root:

```sh
./scripts/audit.sh
lake env lean scripts/Inventory.lean > paper/inventory.tsv
python3 -I paper/gen_inventory.py paper/inventory.tsv paper/inventory.tex
```

If the counts change, update the numbers in the abstract, Section 1 ("Discipline") and
Section 10 ("Footprint"). They currently read 120 declarations: 95 theorems, 24 definitions and
1 structure. Of these, 93 use no axioms, 16 use only `Quot.sound`, 9 only `propext`, and 2 both.

## Before submission

- [ ] Fill in the author, affiliation, email, date and repository URL placeholders.
- [ ] Complete the acknowledgements, including any disclosure of AI assistance required by
      arXiv and the target venue.
- [ ] Check every `refs.bib` entry marked `% VERIFY` against its primary source. Most urgent:
      Peregrin (primary text not read; the paper relies on secondary summaries of his
      argument), Fermüller–Hafner (co-author's given name), Kirchner 2024 (venue), and the
      Lawvere entries.
- [ ] Search the Peregrin, Restall and Berto literature for prior statements of
      Theorem 9.2(i) before relying on the "not found in this form" sentence in Section 9.
- [ ] Read through `build/main.pdf` for layout problems the log cannot catch.
