# Reference verification log (Paper III)

Checked 2026-12-20. Entries shared with Papers I–II are copied from `paper2/refs.bib` and logged in
`paper/REFERENCES_VERIFIED.md` and `paper2/REFERENCES_VERIFIED.md`. This file covers Paper III's
new entries. † = confirmed from a primary record retrieved during the check (Crossref JSON).
Springer's chapter pages required a login and could not be read; abstracts and volume numbers
were taken from search results quoting Springer and dblp.

| Key | Status | Source of truth | Claim checked | Changes made |
|---|---|---|---|---|
| `paperII` | pending | — | Companion paper. | arXiv identifier to add once Paper II is posted. |
| `boutin1997` | verified | Crossref doi:10.1007/BFb0014565 (†): title, sole author Samuel Boutin, *Theoretical Aspects of Computer Software*, pp. 515–529, 1997, Springer Berlin Heidelberg; parent volume doi:10.1007/BFb0014544 (†), TACS'97, eds. Abadi and Ito. LNCS volume 1281 from Springer/dblp listings (search). | Abstract (quoted in search results): computational reflection yields efficient, certified decision procedures; a decision procedure on abelian rings developed in Coq. Supports "proving ring identities by computing normal forms inside the logic goes back to Boutin's reflection". | None to the entry. |
| `gregoire2005` | verified | Crossref doi:10.1007/11541868_7 (†): title, authors Benjamin Grégoire and Assia Mahboubi, *Theorem Proving in Higher Order Logics*, pp. 98–113, 2005; parent volume doi:10.1007/11541868 (†), TPHOLs 2005, eds. Hurd and Melham. LNCS 3603 from Springer listing (search). | Abstract: a new reflexive Coq tactic for ring equalities, for rings or semirings, "using the Leibniz equality or a setoid equality". Supports "refined for Coq". | **Citing sentence corrected:** the paper had presented "rings whose equality is an explicit relation" as a property these tools do not aim at; Grégoire–Mahboubi already support setoid equality. Now: their tactic covers setoid rings; ours differs only in living inside the axiom-free development. |
| `hardywright2008` | verified (bibliographic); partial (contents) | OUP India product page "An Introduction to the Theory of Numbers (Sixth Edition)", ISBN 9780199219865; Open Library record (Oxford University Press, 15 Sep 2008, revised by Heath-Brown and Silverman). | Contents checked in the **5th edition** (ProofWiki listing): ch. IV "Irrational numbers"; ch. XII fundamental theorem in k(1), k(i), k(ρ), including the Gaussian integers; chs. XIV–XV quadratic fields, including real Euclidean fields such as k(√5). The 6th edition's chapter numbering was not seen; the golden ratio's treatment was not located. | **Citing sentence narrowed:** "Gaussian numbers … and of the golden ratio" → "Gaussian integers, the irrationality of √p, and the arithmetic of quadratic fields such as ℚ(√5)"; no chapter pinpoints. |

Sources consulted: api.crossref.org records for the four DOIs above; dblp record conf/tacs/Boutin97;
springerprofessional.de listing of the Grégoire–Mahboubi chapter; india.oup.com product page;
openlibrary.org/isbn/9780199219865; proofwiki.org listing of the 5th edition's contents.
