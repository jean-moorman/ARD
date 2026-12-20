# Reference verification log (Paper I)

Checked 2026-12-19. Each row records the record of truth used, the citing sentence checked, and what
changed. Status: **verified** (metadata and claim confirmed), **corrected** (entry or citing
sentence changed), **added**, **removed**, **partial** (metadata confirmed; a detail needs library
access). Quotes marked † were read directly from the primary text during this session; the others
come from the checking agents' reading of the primary text and were spot-checked.

| Key | Status | Source of truth | Claim checked | Changes made |
|---|---|---|---|---|
| `peregrin2011` | corrected | Author PDF jarda.peregrin.cz/mybibl/PDFTxt/569.pdf; volume contents (next paper p. 169) | Paper said Peregrin argues the logic arising from incompatibility is intuitionistic and that 9.2 formalizes his diagnosis. **Not what he says.** † p. 158: inference (Koslow) yields intuitionistic logic; † pp. 164–166: the Koslow/Brandom–Aker divergence "stems from the discipline that Koslow, in contrast to Brandom and Aker, adds", i.e. negation constraints. | Pages 157–168; address. §9 opening and Contribution 3 reworded; "secondary summaries" sentence removed. Now cited only for his negation-constraint account. |
| `peregrin2008` | added | doi:10.5840/philtopics200836221; author PDF 524.pdf | † p. 107: "this definition of inference leads us, almost inescapably, into the realm of classical logic … Boolean (rather than, say, Heyting) algebra". This is the diagnosis Theorem 9.2 makes exact. | New entry; cited in Contribution 3, §9, related work. |
| `brandom2008` | verified | doi:10.1093/acprof:oso/9780199542871.001.0001; OUP PDF on Brandom's Pitt course page | p. 121 definition of incompatibility-entailment; p. 139 S5/classical; p. 123 symmetric relations only; † pp. 171–172 (App. 4 §2.3 "Intuitionism"): intuitionistic consequence fails defeasibility exactly at "those classical inferences that do not hold good in the intuitionist setting" (¬¬p). | DOI, address. Pinpoint pages added. The "not found in this form" sentence now credits this passage and narrows novelty to the exact (i), (iv) and the mechanization. |
| `restall2000` | verified | doi:10.1093/jigpal/8.6.853 (Crossref †) | Thm 1.10, p. 855: A ⊢ ~~A valid in a frame iff compatibility is symmetric (compatibility frames). Main result is a frame condition for DNE (Thm 2.6). | DOI; text says "in compatibility frames" and cites Thm 1.10; related work says "introduction and elimination". |
| `berto2015` | partial | doi:10.1093/mind/fzv026 (Crossref †) | Cited only for negation as a modality (abstract). Full text needs library access. Symmetry ⇔ DNI is **not** credited to Berto (it is Restall's). | DOI. |
| `simonelli` | corrected | doi:10.1093/pq/pqad078 (Crossref †) | Published: *Phil. Quarterly* 74(2):658–682 (2024). Defends symmetry; credits the correspondence to Restall. | `@misc` → `@article`; citing sentence separates Restall's theorem from Simonelli's argument. |
| `fermuller2009` | corrected | Logica Yearbook 2009 contents | *Logica Yearbook 2009*, ed. Peliš, College Publications 2010, pp. 81–95 (end page from Fermüller–Hafner's citation; could be 96). | `@incollection`, year 2010. |
| `fermuller2022` | corrected | TU Wien repositum; doi:10.34726/6199 (resolves †) | Co-author Johannes Hafner; *Logica Yearbook 2021*, ed. Sedlár, pp. 77–98. † p. 5 Fact 1: over ¬, ∧ classical and intuitionistic validity coincide. | `@incollection`; line 649 "Fermüller\'s" (typeset as "Fermüllerś", and miscredited the co-authored paper) rewritten; one sentence on their related point added. |
| `lawvere1991` | corrected | doi:10.1007/BFb0084208 (Crossref †); lawverearchives.com PDF | † p. 7: terminal object "pure Being", initial "non Being". His "Becoming" is a class of categories / codiscrete objects (pp. 2, 5, 7), **not** 0 → X → 1. | DOI, editors, proceedings title; pinpoint p. 7. |
| `lawvere1992` | corrected | doi:10.1515/9783110870299.14 (Crossref †) | † pp. 28–29: "identify the initial and terminal objects with Hegel's 'non-being' and (pure) 'being'". No 0 → X → 1. | DOI, editors' full names, subtitle; pinpoint pp. 28–29. |
| `lawvere1994` | corrected | doi:10.1093/philmat/2.1.5 (Crossref †) | No Hegel, no initial/terminal objects; only the general unity-of-opposites notion (p. 11). | DOI; removed from the nothing/being citations; kept only for the general notion. |
| `lawvere1996` | corrected | doi:10.1007/BF00122250 (Crossref †) | General notion (p. 168); "being vs. non-being" named in passing (p. 174). | DOI, issue 2–3; same narrowing as 1994. |
| `schreiber2013` | removed | arXiv:1310.7930 | Contains only a one-paragraph Hegel remark (§1.1.4, p. 41), not the *Science of Logic* dictionary. | Entry and citation removed; dictionary credited to `nlab-sol`, `nforum-sol`. |
| `nlab-unity` | corrected | ncatlab.org/nlab/show/adjoint+modality (redirect target; git mirror ncatlab/nlab-content †) | † "one might call ∅ 'nothing', call ∗ 'being' and then call this unity of opposites 'becoming'": the 0 → X → 1 reading is the nLab's own suggestion. | Title "Adjoint modality", section, revision date. Intro, §8 and related work now attribute *becoming* to the nLab, not Lawvere. |
| `nlab-being` | verified | ncatlab.org/nlab/show/category+of+being | ∅ ⊣ ∗ as nothing / pure being, credited to Lawvere 1991 p. 7. | Revision date. |
| `nlab-sol` | verified | ncatlab.org/nlab/show/Science+of+Logic | Unit type = pure being, empty type = nothing; called "a proposal". | Revision date. |
| `nforum-sol` | corrected | nForum threads 5382 and 5586 (Wayback) | 5382 "Science of Logic" (2013); 5586 "category of being" (2014–2020). | Title and note. |
| `glivenko1929` | corrected | Bull. Acad. Roy. Belgique (5) 15:183–188 (scan read by agent) | Proves only the logical results (¬¬ of classical tautologies intuitionistically provable). "Regular elements of a Heyting algebra go back to Glivenko" was **overstated**. | Sentence reworded; algebraic form credited to `frink1962`, `rasiowa1963`. |
| `frink1962` | added | doi:10.1215/S0012-7094-62-02951-4 (Crossref †) | Pseudocomplements in semilattices (Glivenko–Frink). Content attested by secondary sources. | New entry. |
| `rasiowa1963` | added | zbMATH 0122.24311 | Standard algebraic reference. Theorem number not checked. | New entry. |
| `spinoza-ep50` | corrected | Hackett 2002, ISBN 978-0-87220-620-5; Latin via Stern 2016 (doi:10.1017/hgl.2016.2 †) | Spinoza wrote *determinatio negatio est*; *omnis determinatio est negatio* is Hegel's restatement. Intro attributed the latter to both. Shirley page needs library access. | Intro sentence reworded; entry date/address. |
| `hegel-sol` | partial | doi:10.1017/9780511780240 (Crossref †) | Phrase in the Remark to "b. Quality" (Book I, Sect. I, ch. 2, A). di Giovanni page needs library access. | DOI, series, full name. |
| `johnson1921` | verified | archive.org scan | Ch. XI "The Determinable" (p. 173); §4 p. 181: determinates under one determinable are incompatible. | Pinpoint ch. XI. |
| `hottbook` | verified | HoTT book (2013) | Lemma 3.5.1 / Def. 4.6.1 (subtypes of prop-valued families; embeddings); Lemma 3.11.3 (contractible ⇔ inhabited mere proposition ⇔ ≃ 1). "Terminal" is not the book's word. | Pinpoints; sentence reworded to the book's terms. |
| `johnstone2002` | partial | doi:10.1093/oso/9780198534259.001.0001 | Volume 1 (Oxford Logic Guides 43). Theorem number for "Boolean iff Ω ≅ 1 + 1" needs library access. | Volume, series, DOI. |
| `carneiro2019` | corrected | github.com/digama0/lean-type-theory v1.0 | CMU MS thesis; impredicative `Prop`, definitional proof irrelevance — but **Lean 3**: no structure eta. | Note "Describes Lean 3"; Lean 4 features now cited to `leanref`. |
| `leanref` | added | lean-lang.org/doc/reference/4.37.1/ (resolves †) | Unit-like eta; funext from `Quot.sound` († `#print axioms funext` = `[Quot.sound]` on v4.37.1). Also: axioms are declared in `Init` (Prelude/Core), not the kernel, and include `sorryAx` (†). | New entry; "Lean's kernel provides three axioms" corrected. |
| `demoura2021lean4` | verified | doi:10.1007/978-3-030-79876-5_37 (Crossref †) | — | DOI, editors. |
| `mathlib2020` | verified | doi:10.1145/3372885.3373824 (Crossref †) | — | DOI. |
| `fitelson2007` | verified | doi:10.1007/s10992-006-9038-7 (Crossref †) | — | DOI. |
| `oppenheimer2011` | verified | doi:10.1080/00048401003674482 (Crossref †) | — | DOI. |
| `benzmuller2014` | verified | doi:10.3233/978-1-61499-419-0-93 (Crossref †) | — | DOI. |
| `kirchner2019` | verified | doi:10.1515/opphil-2019-0015 (Crossref †) | — | DOI. |
| `kirchner2024` | corrected | doi:10.1007/s13218-024-00834-z (Crossref †) | *KI* 38(1–2):95–98; a summary of the dissertation. | Volume, issue, pages, DOI. |
| `kirchner2022thesis` | added | doi:10.17169/refubium-35141 (resolves †) | The full work behind the Isabelle/HOL embedding. | New entry; cited with 2019/2024. |
| `stanford-cm` | verified | mally.stanford.edu/cm/ | Page title "Computational Metaphysics". | — |

## Approvals

The resulting rewordings of Contribution 3, the opening of Section 9, the "not found in this form"
sentence, and the attribution of *becoming* (0 → X → 1) to the nLab rather than Lawvere were
approved by the author on 2026-12-20.

**Reframed 2026-12-20 (approved by the author).** The reading of *becoming* as 0 → X → 1 was
reached independently of the nLab. Both papers now present it as the author's reading of Hegel's
*becoming* and cite the nLab for priority ("the same reading appears on the nLab"), not as its
source.

## Section 9 prior-art search (summary)

- **States the result for Brandom–Aker, informally:** Brandom–Aker themselves, *Between Saying and
  Doing*, App. 4 §2.3, pp. 171–172 (now cited).
- **Informal diagnosis:** Peregrin 2008, p. 107 (now cited). Peregrin 2011 gives a different
  diagnosis (negation constraints).
- **Related, different:** Fermüller–Hafner 2022, Fact 1 (¬/∧ fragment).
- **Secondary summaries that misreport Peregrin:** Coniglio–Toledo, arXiv:2202.10540, pp. 26–27
  (likely source of the original misattribution).
- **Not checked** (an exact statement of 9.2(i) or (iv) could exist there): Hlobil–Brandom,
  *Reasons for Logic, Logic for Reasons* (2024); Peregrin, *Inferentialism* (2014), chs. 7–10;
  Berto 2015 in full; Sequoiah-Grayson and Slivovsky in the Logica Yearbook 2010. PhilPapers and
  Google Scholar were not reachable from the checking environment.

## Side finding (not in the paper)

In Peregrin's 2011 framework, once entailment is defined from incompatibility ((⊢⊥1), (⊢⊥2)), his
intuitionistic negation clauses (¬1), (¬2) already yield ¬¬A ⊢ A, and (¬2) alone yields (¬3), the
clause he identifies as the source of classicality. Proved axiom-free in a scratch Lean file
(`dne_in_standard_gis`, `neg3_in_standard_gis`), not yet in the project. This supports Theorem
9.2's location of the classicality over Peregrin 2011's. Using it in the paper requires moving the
proof into a project module and a CLAIMS row.

## Still needing library access

Berto 2015 full text; di Giovanni page for Hegel's Remark; Shirley page for Letter 50; *Elephant*
theorem number; Frink and Rasiowa–Sikorski theorem numbers; Hlobil–Brandom 2024; Peregrin 2014.
