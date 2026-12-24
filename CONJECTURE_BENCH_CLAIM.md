# ConjectureBench Claimed-Result Submission Templates

Submit at: `https://github.com/bespokelabsai/conjecture-bench/issues/new?template=claimed-result.yml`

---

## 1. `ljcr-c-18-11-3` ($C(18, 11, 3) = 10$)

- **Title**: `[Claim] ljcr-c-18-11-3: Exact value C(18, 11, 3) = 10 proved via Lean 4 reduction and 92 drat-trim verified DRAT certificates`
- **Problem ID**: `ljcr-c-18-11-3`
- **Problem link**: `https://github.com/bespokelabsai/conjecture-bench/blob/main/problems/families/ljcr-covering-designs/records.json`
- **Result type**: `Proof`
- **Claim summary**:
  We prove that `C(18, 11, 3) = 10`, closing the open gap `9 <= C(18, 11, 3) <= 10` listed in the La Jolla Covering Repository. A zero-`sorry`, zero-`native_decide`, zero-`bv_decide` **Lean 4 (v4.36.0)** formalization (`lean/C18_11_3_Upper.lean`, `lean/C18_11_3_Lemma1.lean`, `lean/C18_11_3_OrbitsData.lean`, `lean/C18_11_3_Orbits.lean`, `lean/C18_11_3_DoubleLex.lean`, strictly standard axioms) proves: (1) the explicit upper bound `C(18, 11, 3) <= 10` (`covering_property`); (2) `r_p >= 5`, `exists_degree_five`, and `lambda(p, q) >= 2`; (3) exact `S_5 x S_17` completeness and pairwise non-isomorphism of the **92 canonical top-half orbits** (`covering9_reduces_to_orbits92`, matching `proof_c18_11_3/top5_orbits.txt` verbatim); and (4) soundness of exact Class-wise Double-Lex symmetry breaking (`exists_doubleLex_rep`). All 92 bottom-half `4 x 17` completion problems (`proof_c18_11_3/cnfs/orbit_00.cnf` .. `orbit_91.cnf`) with exact Class-wise Double-Lex are refuted by CaDiCaL 1.7.4 (`32.71 MiB` total binary DRAT proofs across 92 certificates; earlier weakened-lex run was `294.54 MiB`), and all 92/92 proofs pass `drat-trim` (`s VERIFIED`). Positive SAT sanity checks on the identical encoder confirm `SATISFIABLE` for `b = 10, uncovered = 0` (0/816 uncovered triples) and `b = 9, uncovered <= 3` (matching the explicit near-covering leaving only 3 uncovered triples).
- **Durable result artifact**: `https://github.com/FromPxyTermux/c18-11-3-drat-proof`
- **External validation or publication status**:
  Reduction and upper bound are kernel-checked in Lean 4 (v4.36.0, standard axioms only). All 92 subproblem refutations are machine-checked (`92/92 s VERIFIED`) using [`drat-trim`](https://github.com/marijnheule/drat-trim), and top-half orbit completeness is additionally cross-checked by C++20 backtracking (`proof_c18_11_3/enum_top5.cpp`) and Python Bron–Kerbosch enumeration (`proof_c18_11_3/prove_and_verify_c18_11_3.py`).

---

## 2. `ljcr-c-33-25-5` ($C(33, 25, 5) \ge 11$)

- **Title**: `[Claim] ljcr-c-33-25-5: Lower bound C(33, 25, 5) >= 11 (generalized to C(8m+1, 6m+1, 5) >= 11 for m >= 2) proved in pure Lean 4`
- **Problem ID**: `ljcr-c-33-25-5`
- **Problem link**: `https://github.com/bespokelabsai/conjecture-bench/blob/main/problems/families/ljcr-covering-designs/records.json`
- **Result type**: `Proof`
- **Claim summary**:
  We prove `C(33, 25, 5) >= 11`, improving `10 <= C(33, 25, 5) <= 12` to `11 <= C(33, 25, 5) <= 12` (beating the Schönheim bound `10` by `+1`), and generalize it to the sharp infinite family `forall m >= 2, C(8m+1, 6m+1, 5) >= 11` (sharp at `m = 1`: `C(9, 7, 5) <= 9 <= 10`). Both proofs are **100% pure Lean 4 (v4.36.0)** kernel-verified with zero SAT/DRAT dependency, zero `sorry`, zero `native_decide`, zero `bv_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`: `CoveringDesign.C33_25_5.C33_25_5_no_covering_10` (`lean/C33_25_5_Lower.lean`) and `CoveringDesign.Families.covering_lb_11_t5` / `C33_25_5_ge_11` (`lean/CoveringFamilies/FamilyT5.lean`), plus sharpness witness `C9_7_5_covering_9` (`lean/CoveringFamilies/Sharpness.lean`).
- **Durable result artifact**: `https://github.com/FromPxyTermux/c18-11-3-drat-proof`
- **External validation or publication status**:
  100% kernel-verified in Lean 4 (v4.36.0). Independently cross-checked by 6 `drat-trim` `s VERIFIED` certificates in `frontier_proof_tests/c33_25_5_L10/` (dual-encoder `ext_000_enc{A,B}.cnf` and 4 Tutte–Berge templates).

---

## 3. `ljcr-c-31-21-4` ($C(31, 21, 4) \ge 11$)

- **Title**: `[Claim] ljcr-c-31-21-4: Lower bound C(31, 21, 4) >= 11 (generalized to C(6m+1, 4m+1, 4) >= 11 for m >= 3) proved in pure Lean 4`
- **Problem ID**: `ljcr-c-31-21-4`
- **Problem link**: `https://github.com/bespokelabsai/conjecture-bench/blob/main/problems/families/ljcr-covering-designs/records.json`
- **Result type**: `Proof`
- **Claim summary**:
  We prove `C(31, 21, 4) >= 11`, improving `10 <= C(31, 21, 4) <= 12` to `11 <= C(31, 21, 4) <= 12` (beating the Schönheim bound `9` by `+2`), and generalize it to the sharp infinite family `forall m >= 3, C(6m+1, 4m+1, 4) >= 11` (sharp at `m = 2`: `C(13, 9, 4) <= 10`; also supersedes the SAT/DRAT proof of `C(25, 17, 4) >= 11` in `arXiv:2610.31696`). The theorem is **100% pure Lean 4 (v4.36.0)** kernel-verified with zero SAT/DRAT dependency, zero `sorry`, zero `native_decide`, zero `bv_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`: `CoveringDesign.Families.covering_lb_11_t4` / `C31_21_4_ge_11` (`lean/CoveringFamilies/FamilyT4.lean`), using the unified link classification `unique_link_structure` (`lean/CoveringFamilies/LinkClassification.lean`), plus sharpness witness `C13_9_4_covering_10` (`lean/CoveringFamilies/Sharpness.lean`).
- **Durable result artifact**: `https://github.com/FromPxyTermux/c18-11-3-drat-proof`
- **External validation or publication status**:
  100% kernel-verified in Lean 4 (v4.36.0). Independently cross-checked by the Lean 4 reduction in `lean/C31_21_4_Reduction.lean` (`covering10_reduces_to_canonical_ext`) and 3 `drat-trim` `s VERIFIED` certificates in `frontier_proof_tests/c31_21_4_L10/` (`phi_list.cnf` and dual-encoder `ext_000_enc{A,B}.cnf`).
