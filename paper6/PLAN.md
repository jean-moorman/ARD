# Paper VI: the phase circle (plan, 2026-12-23; nothing drafted)

Title chosen by the author 2026-12-23: *The Circle from Halving: Angle, Arc Length and Winding Without Axioms in Lean 4*.

Scope proposed: G47-G50, G52-G54 (417 declarations before the additions). G51 (the line through two points) moves to Paper VII.
`strengthenings.lean`: proved, to add to 48 and 52 once the outline is approved: `4 sqrt 2 <= 2 pi` (was 4), and strict decrease of
Re e on the half turn at all real angles (was rational).

## Prior work (search of 2026-12-23; * = confirmed a second time)

- *Grinberg, Hijab, arXiv:2611.23318 (14 Nov 2026): the same construction on paper (angle by bisection, 2 pi by polygons, the
  homomorphism), classical. Recheck for new versions.
- *Turek-Grzybowski, Cubical Agda, github.com/marcinjangrzybowski/cubical, branch book-cauchy-reals, `CircleMore.agda`:
  `Circle≃distCircle` (R/Z = circle, constructive, --safe) via power series; one lifting step (`unwindDistCirclePathStep`).
- de Rauglaudre, Trigonometry without pi (Rocq), doi:10.5281/zenodo.15304072: the half-angle formula and halving; assumes decided equality.
- Bourbaki, General Topology VIII.2 (e with one turn as unit). Shulman, MSCS 28(6) 2018, doi:10.1017/S0960129517000147, Thm 9.19.
- Babilio et al., Results Math. 81:27 (2026), doi:10.1007/s00025-025-02569-1. Bertot-Allais, JFR 7(1) 2014, doi:10.6092/issn.1972-5787/4343.
- Mathlib (homeomorphCircle, isCoveringMap_exp, liftPath, windingNumberIso); Mizar TOPREALB, TOPALG_5 (2005); HOL Light; Isabelle.
- Bishop-Bridges 1985 (winding number, piecewise differentiable); Bridges arXiv:2502.09784, 2410.11058; C-CoRN (LNCS 3119, 88-103);
  Licata-Shulman LICS 2013; Petron constructive_lean.
- **Berg, Julian, Mines, Richman, The constructive Jordan curve theorem, Rocky Mountain J. Math. 5(2) (1975) 225-236,
  doi:10.1216/rmj-1975-5-2-225. READ (Section 3).** Index of a uniformly continuous closed path (modulus omega) about a point off
  it: sum of the small angles along a fine mesh, over 2 pi; Prop. 1 an integer; Prop. 3 and after: independent of the mesh. This is
  our discrete winding number (54, `DPath`). "The constructive theory of angles in the Euclidean plane is straightforward and will
  be assumed" (p. 229): our 47-53 supply that theory. No path lifting to the line.
- Palmgren, From intuitionistic to point-free topology, U.U.D.M. Report 2005:47 (20 Dec 2005), preprint of the 2009 chapter
  (doi:10.1007/978-1-4020-8926-8_12). READ (preprint, archived copy). Path and homotopy joining, metric and point-free; nothing on the
  circle, lifting, covering maps or winding. Quotes Beeson (Foundations of Constructive Mathematics, pp. 26-27): for metric spaces and
  uniformly continuous functions the standard homotopy theory is "quite straightforwardly constructive".
- Bishop-Bridges ch. 5: only the contents and the first two pages (publisher's preview) read; Section 4 is "The Winding Number". By
  Bridges arXiv:2502.09784, Section 5, their (5.4.3) is (1/2 pi i) times the integral of dz/(z - zeta), an integer, for piecewise
  differentiable closed paths. Section 4 itself NOT seen: say so, or check a library copy.

Do not claim: a new construction of angle or pi; the first constructive or formal R/Z = S^1; the first formal cover, lifting or
winding; **constructive winding numbers for merely continuous loops (1975)**; that lifting is hard constructively (Beeson).
May claim, as "we found no earlier": a formalization of the angle map by bisection; a constructive proof carrying it through to
R/Z = S^1; 2 pi as the least Lipschitz constant; a written-out constructive proof of path lifting for the circle with explicit
moduli, and its formalization; no axioms.
