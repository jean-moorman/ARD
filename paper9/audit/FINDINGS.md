# Independent audit of the draft, 2026-12-23 (findings verified, NOT yet applied: the paper is parked)

No theorem false; counts, footprints, tags and all cited names check out. `T1`-`T4.lean` hold the counterexamples and the proved
strengthenings (compile with `lake env lean` from the repository root; not part of the library).

To fix in the prose:
1. Abstract: "a map that reverses an order has no mediator..." needs "and keeps two comparable points apart" (constant maps, T1).
2. Abstract, contribution 3: the powers of the circle and the covers that do not split are proved directly, not from the criterion.
3. Conclusion: restore the hypothesis on deck motions; the last sentence on the quaternions has the reason backwards.
4. After Thm 3.4: "false without a class of maps" is for the integers only. Introduction: drop "only because there is a plane".
8. Def. 3.1: let the relation be an equivalence (reflexivity is used, T1).
9. Introduction: an act mediator must also respect equality (T1).
10. Contribution 2: n > 0.
11. After Thm 5.1: say that any motion mediates its own double; the content is that the double is a deck motion.
12. Artifact, Sections 2 and 11: the modules also use other `Geometry` modules (48, 51, 52, 54-59, 61, 63); |z| is from 48.
13. Citations: `Circle.halfTurn_eqv_neg`, `Vec3.rot_isRotation`, `Cover.rot_fibre`; drop or prove "smallest lifts" and "do not commute".
14. `audit.sh` builds, it does not rebuild. `Geometry` is not on the public main branch: push before posting.

To prove (short, no axioms, done in T2/T4), adding to modules 67 and 72:
5. `crossed_not_no_act`: the crossed map of negation has no act on pairs of propositions (now: Booleans only).
6. `axis_square_any`: rotations about any axis agree iff the squares agree (now: the axis i only).
7. `tn_eq_rot`, `tower_e`: module 47's t_n is e(1/2^n).
