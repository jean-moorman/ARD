# Paper VII: plan (2026-12-23; nothing drafted; awaits the author's approval)

Modules: G55-G60, G68, G69 (561 declarations), plus module 76 (no axioms):

- `Orbit.jitterbug_orbit`: at all weights a, b the jitterbug's twelve points are the places to which the 24 Hurwitz units take the one point (0, a, b).
- `Orbit.rotation_holds`: every rotation of space that keeps the tetrahedron carries the jitterbug's points to its points, at every moment.
- `Orbit.orbit_rotations`, `Orbit.twelve`: the same with the rotations of the tetrahedron, which are twelve, one for each label.
- `Orbit.free_rotations`: while neither weight is 0, different rotations take the point to different places. When exactly one weight is 0
  the points coincide exactly in pairs (`Orbit.pairs_a`, `Orbit.pairs_b`), six in all.

Module 75 (2026-12-23, no axioms): inside and outside as one alternative; the fewest corners that hold the centre are d + 1 in d directions
(2, 3, 4 for line, plane, space); the least number is forced, the regular shape is not (`Corners.lopsided`). Title and wording approved; audited.

Spine, with the gaps closed (77-79, no axioms, not yet audited): reversal gives space (46, 55); two ends give four corners (75); greatest opposition gives the tetrahedron
(77); reversing twice gives turns (78, 72) and the tetrahedron's twelve (68, 76); its turns with reversal give the jitterbug (79). 59 supports; 57 and 69 to an appendix or out.
The prior-work search below does not cover 77-79: repeat it for the simplex bound, Cartan-Dieudonne in space, and pyritohedral orbits.

## Prior work (search of 2026-12-23)

Must cite: Stachel, The HEUREKA-Polyhedron (Colloq. Math. Soc. J. Bolyai 63, 1994, 447-459: the flex and its equation); Koca et al., Quaternionic
representations of the pyritohedral group (SQU J. Sci. 21(2), 2016, arXiv:1506.04600: the same family as quaternion orbits); Voight, Quaternion
Algebras (GTM 288, 11.2: the 24 units and this tetrahedron); Verheyen 1989, doi:10.1016/0898-1221(89)90160-0 (not read); Fuller, Synergetics 460;
Conway-Smith (not read); Harrison, HOL Light platonic.ml, and AFP Platonic_Solids; TauCeti and google-deepmind/formal-papers (24 units, unit
quaternions onto SO(3), polars); AFP Quaternions, Orbit_Stabiliser; DICTO heptahedra (doi:10.5281/zenodo.25209516, defines the jitterbug points in
Lean); de Lima et al. (PVS); Jensen arXiv:1902.00784, Horvath-Prok arXiv:2501.16121, Lovasz 1983 (self-polar bodies); Allamigeon et al. LMCS 18(2:10).

Do not claim: new geometry; first formal quaternion rotations, 24 units, cube-octahedron polarity, or jitterbug in Lean.
May claim as "we found no earlier": [WITHDRAWN 2026-12-24: the rigid flex is in latticedefect/rh-lean, JitterbugStates.lean and Jitterbug.lean, Nov-Dec 2026; checked at the source] the formal "iff" for the 24 units
and the geometric tetrahedron; the four solids and the negated polar in one statement; the constructive hulls with explicit weights; no axioms.
A referee will find routine: quaternion rotations, the six integer roots of -1, radius = edge, finite duality checks.
Only one symmetric path of the linkage is treated; Stachel shows a second motion. Repeat the Lean search before submission.


## Second search, corners (2026-12-24; full report was in the session scratchpad; [T] text read, [M] metadata only, [2] second hand)

- Bound d + 1: Davis 1954 [M; his Thm 3.7 through Hare-Song, 2]; Hare-Song arXiv:1509.07496 [T]; Steinitz 1913 [M] is the UPPER bound 2d (through Barany-Qi, 2): do not credit him with ours. Mathlib
  `interior_convexHull_nonempty_iff_affineSpan_eq_top` [T] implies it classically. May say: found no earlier formal statement of this bound, none constructive.
- Alternative: **Berger-Svindland APAL 173 (2022) 103059 [T]: Farkas iff LPO; Props. 5-6 assume the alternative for negated goals.** Berger-Svindland 2016 (separation iff Markov) [T, first pages]. Farkas 1902, Stiemke 1915, Bartl 2008, 2012 [M].
  Formal: Coq-Polyhedra (intuitionistic, decidable order), Dvorak-Kolmogorov (classical), Tau Ceti Alternative.lean (classical), AFP Farkas. May say: no earlier formal theorem of the alternative over constructive reals.
- Simplex bound: Rankin 1955 Thm 1(ii) [T], no uniqueness there; Fickus et al. arXiv:1708.08879 [T] equality. **leaps-in-bounds (Lean/Mathlib, 7 Dec 2026) `simplex_inner` has the inequality.** May say: no earlier formal proof of
  the equality case or of the tetrahedron classification. REPEAT THE SEARCH JUST BEFORE POSTING. Not searched at source: AFP, HOL Light/Flyspeck, Agda.

## Second search, reversals (2026-12-24): see `prior/reversals.md`; full corners report in `prior/corners.md`

- Coxeter 1946 has our quaternion of two reflections and "every rotation is two"; Wildberger arXiv:2612.14416. May say: no earlier proof without excluded middle, nor the split into outright / doubly refuted / `llpo3`.
- Rastanawi-Rote arXiv:2205.04965 has the zero coordinate for the PYRITOHEDRAL group (the twelve rotations with reversal), so closure under reversal is automatic there. The converse (reversal keeps no others) was not found stated; call it elementary.
- Overlap in Lean checked at the source by us: `simplex_inner` (leaps-in-bounds, commit 0ccf4bb) and the jitterbug files (rh-lean, commit 177302e). Cite only those two files of the latter.
- Second hand or incomplete data: Stachel's editors and publisher, Fuller's Synergetics, Lovasz 1983, last page of Koca et al. 2016 (149 or 150), Davis's theorem number.
- REPEAT the search just before posting.
