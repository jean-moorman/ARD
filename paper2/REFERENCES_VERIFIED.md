# Reference verification log (Paper II)

Checked 2026-12-20. Entries shared with Paper I are copied verbatim from `paper/refs.bib` and
logged in `paper/REFERENCES_VERIFIED.md`. This file covers Paper II's own entries and the
Paper II sentences citing shared entries. † = confirmed directly during this session (Crossref
record, retrieved text or rendered scan); other quotes come from the checking agent's reading of
the primary text.

## Paper II's own entries

| Key | Status | Source of truth | Claim checked | Changes made |
|---|---|---|---|---|
| `paperI` | pending | — | Companion paper. | Author filled in; arXiv identifier to add once Paper I is posted. |
| `lawvere1969` | verified | doi:10.1007/BFb0080769 (†); TAC Reprints 15 (2006) | Thm 1.1 (fixed-point property); "the famed 'diagonal argument' is of course just the contrapositive of our theorem"; Cantor as Cor. 1.2. | Editor, DOI, reprint note; pinpoint Thm 1.1 and Cor 1.2. |
| `baezdolan2001` | verified | doi:10.1007/978-3-642-56478-9_3 (†); arXiv:math/0004133 | Finite sets as a categorified ℕ with ⊔ and × as + and × (abstract; §3 "Natural Numbers and Finite Sets"). | DOI, arXiv id; "starting point of categorification" → "where Baez and Dolan begin their account of categorification" [§3]. |
| `lambek1968` | corrected (wording) | doi:10.1007/BF01110627 (†); GDZ scan, p. 153 read † | Lemma 2.2: "If (1, T) has a terminal object f : F → T(F), then f is an isomorphism", where (1, T) has objects A → T(A), i.e. coalgebras. The initial-algebra form is the dual. Lambek does not mention ℕ. | Issue 2, DOI. Sentence now separates Dedekind (ℕ is initial: definition by induction) from Lambek (initial ⇒ fixed point, stated dually). |
| `dedekind1888` | verified | JFM 20.0049.05 | §71 simply infinite systems; §126 definition by induction (initiality); §132 categoricity. § numbers checked in Beman's translation. | Pinpoints §126, §132. |
| `stanley2011` | corrected | doi:10.1017/CBO9781139058520 (†) | §1.1: explicit-bijection proofs are "combinatorial" or "bijective" proofs (checked in the 2011 draft). | Series CSAM 49, DOI, pinpoint §1.1. |
| `troelstra1988` | corrected | Studies in Logic 121, doi:10.1016/S0049-237X(09)X7019-9 (†) | Vol. I has no Heyting-algebra chapter. | Volume I made explicit; no longer cited for Heyting algebras. |
| `troelstra1988b` | added | Studies in Logic 123 (publisher's table of contents) | Vol. II ch. 13 §4: Heyting algebras. Page needs library access. | New entry; "Background on Heyting algebras" now cites vol. II ch. 13 and Johnstone. |
| `lang2002` | partial | doi:10.1007/978-1-4613-0041-0 (†) | Grothendieck group location needs library access. (Weibel, *The K-book*, II.1.1(d), states the pairs-modulo construction of ℤ explicitly; not cited.) | Revised 3rd ed., address, DOI. |
| `coqQArith` | corrected (dead URL) | rocq-prover/stdlib tag V9.1.0 (released 2026-02-10 †), `theories/QArith/QArith_base.v` † | l. 23 `Record Q : Set := Qmake {Qnum : Z; Qden : positive}`; l. 48 `Definition Qeq (p q : Q) := (Qnum p * QDen q)%Z = (Qnum q * QDen p)%Z`; l. 170 `Instance Q_Setoid : Equivalence Qeq`. A record with setoid equality, not a quotient. | Versioned URL (resolves †); "Rocq (formerly Coq)"; "exactly … also without axioms" replaced by the precise description (the axiom claim was not checked). |
| `bishop1985` | partial | doi:10.1007/978-3-642-61667-9 (†) | Book not read; a secondary source quotes pp. 15–16 (each set carries an equality that is an equivalence relation). Cross-multiplication construction of ℚ not confirmed. | DOI, address; sentence narrowed to "treats a set as a construction with an equivalence relation as its equality" [ch. 2]. |

## Sentences citing shared entries

| Where | Change |
|---|---|
| Introduction (Lawvere's reading of nothing and being) | Cites only `lawvere1991` p. 7 and `lawvere1992` pp. 28–29 (dropped 1996 and nLab, which do not identify the objects). |
| Related work, "Lawvere" | *Becoming* credited to Hegel (unity of being and nothing, Book I, Sect. I, ch. 1, C) and, as the passage 0 → X → 1, to the nLab; Lawvere cited only for initial/terminal = nothing/being. Approved by the author 2026-12-20; reframed the same day so that 0 → X → 1 is the author's reading of Hegel, with the nLab cited for priority ("makes the same suggestion"), not as the source. |
| Related work, Glivenko | "the double-negation operator of Glivenko" → "double negation, the operator of Glivenko's theorem". |
| Related work, computational metaphysics | `kirchner2024` → `kirchner2022thesis` (the full work). |
| Bibliography | `schreiber2013` removed (no longer cited). |

## Claim checks of the remaining citations (2026-12-20)

| Where | Citation | Check | Result |
|---|---|---|---|
| Intro, Table 1, Facts 2.1–2.3, Props/Thms citing the companion paper (l. 125–131, 230–232, 266, 274, 279, 305, 377, 411, 604, 843, 883, 954) | `paperI` | Each attributed result against Paper I's current statements and Lean: outward order (`outward_iff`, `outward_potential_iff`), initial/terminal characterization (`isInitial_iff`, `isTerminal_iff`), fixed arrow (`swapped_with_arrow_iff`, now also on types), Empty outward-above every type (`outward_empty`), collapse ⇔ EM (`eq_false_or_eq_true_iff_em`), exact involution ⇔ EM (`not_not_eq_iff_em`), per-universe results. | All supported. |
| Method, function extensionality | `hottbook` | Book HoTT §2.9 "Π-types and the function extensionality axiom": funext is an axiom of intensional type theory. | Pinpoint §2.9 added; "where it is an axiom" made explicit. |
| Related work, rationals | `mathlib2020` | Was: "Mathlib uses a normalized representation and classical logic". Core Lean 4.37.1 now has `Rat` (`Init/Data/Rat/Basic.lean`: `num`, `den`, `den_nz`, `reduced` coprime) †; `#print axioms Rat.add` = `[propext, Classical.choice, Quot.sound]` †. | Reworded to the checked fact: Lean's own `Rat`, in core and used by Mathlib, is normalized, and even its addition depends on `Classical.choice`. |
| Related work, division and primes | `mathlib2020` | Mathlib formalizes division with remainder, Euclid's lemma, infinitude of primes and unique factorization. | Supported (standard library content). |
| Related work, Theorem 4.2 | none (was "a standard fact") | The fact needs a nontrivial algebra (in the one-element algebra ⊥ = ⊤). | Reworded as an immediate computation for nontrivial Heyting algebras (⊥→⊥ = ⊤, ⊤→⊥ = ⊥, x→⊤ = ⊤); no citation needed. |
| Related work, determinables | `spinoza-ep50`, `hegel-sol`, `johnson1921` | "The theme … runs from Spinoza through Hegel to Johnson." | Supported (see Paper I log). |

## Still needing library access

Lang (Grothendieck group location); Troelstra–van Dalen vol. II ch. 13 §4 page and vol. I
Glivenko location; Bishop–Bridges pp. 15–16 and the rationals; Stanley's printed example
numbering; Dedekind's 1888 title-page wording.

**`frege1884` — corrected (checked 2026-12-21).** Record of truth: SUB Göttingen catalog record via
Deutsche Digitale Bibliothek (item 2LXFRIIS5QYASQ7C2HTSBZWFGNOE7LPG; PPN606796916; "Breslau :
Koebner, 1884", "XI, 119 S"), and the title page of the first edition (Project Gutenberg #48312,
transcribed from the Harvard copy): "Die Grundlagen der Arithmetik. Eine logisch mathematische
Untersuchung über den Begriff der Zahl von Dr. G. Frege … Breslau. Verlag von Wilhelm Koebner.
1884." Changes: subtitle without the hyphen ("logisch mathematische"), capitals protected from
BibTeX; pinpoint §§63, 79 added (table of contents: §63 "Die Möglichkeit der eindeutigen Zuordnung
als solches", §79 "Definition des Folgens in einer Reihe"; body text of those sections not
re-read).
