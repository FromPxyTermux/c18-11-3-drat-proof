# Lean 4 Kernel-Verified Formalization for $C(18, 11, 3) = 10$

This directory contains a complete, zero-`sorry`, zero-`native_decide`, zero-`bv_decide` **Lean 4 (v4.36.0)** formalization of the entire mathematical reduction underlying the proof of $C(18, 11, 3) = 10$.

Every main theorem and certificate depends **strictly on standard Lean axioms** (`[propext, Classical.choice, Quot.sound]` or `[propext]` only).

## Modules

| Module | Theorems / Certificates | Axioms |
|---|---|---|
| `C18_11_3_Upper.lean` | `CoveringDesign.blocks_length`, `wellFormed_true`, `covers_true`, `covering_property` (explicit 10-block covering of all $\binom{18}{3}=816$ triples $\Rightarrow C(18,11,3) \le 10$) | `[propext, Classical.choice, Quot.sound]` |
| `C18_11_3_Lemma1.lean` | `CoveringDesign.point_degree` (Lemma 1: $r_p \ge 5$), `exists_degree_five` (Corollary: $\exists p_0,\, r_{p_0} = 5$), `pair_cooccurrence` (Lemma 2: $\lambda(p,q) \ge 2$) | `[propext, Classical.choice, Quot.sound]` |
| `C18_11_3_OrbitsData.lean` | Pure Lean 4 (zero Mathlib) verbatim copy of `../proof_c18_11_3/top5_orbits.txt` (`orbits92`), plus kernel-checked certificates `orbits92_all_valid`, `orbits92_canon_distinct`, `edgeWitnesses_ok`, `cert_4star_ok` (25 $\to$ 4), `cert_2star_ok` (128 $\to$ 44), `cert_1edge_ok` (394 $\to$ 44) | `[propext]` |
| `C18_11_3_Orbits.lean` | `CoveringDesign.Orbits.validTop5_equiv_orbits92` (completeness), `orbits92_sound` (soundness), `orbits92_pairwise_nonisomorphic` (exact count = 92), `covering9_reduces_to_orbits92` (end-to-end reduction from any 9-block covering to `orbits92`) | `[propext, Classical.choice, Quot.sound]` |
| `C18_11_3_DoubleLex.lean` | `CoveringDesign.DoubleLex.exists_doubleLex_rep` (soundness of Class-wise Double-Lex symmetry breaking on the bottom $4 \times 17$ matrix via maximizing the 68-bit row-major score $\Phi(Y)$ over $S_4 \times \prod_k S_{|C_k|}$) | `[propext, Classical.choice, Quot.sound]` |

## Verification Boundary

- **Lean 4 kernel-verified (this directory)**:
  1. The upper bound $C(18, 11, 3) \le 10$.
  2. Lemma 1 ($r_p \ge 5$ & existence of a degree-5 anchor point $p_0$) and Lemma 2 ($\lambda(p,q) \ge 2$).
  3. Exact $S_5 \times S_{17}$ classification of all valid top-half derived designs into **exactly 92 non-isomorphic canonical orbits** matching `../proof_c18_11_3/top5_orbits.txt` verbatim, together with the end-to-end reduction `covering9_reduces_to_orbits92`.
  4. Soundness of Class-wise Double-Lex symmetry breaking on the bottom $4 \times 17$ incidence matrix.
- **Externally verified by `drat-trim` (`../proof_c18_11_3/`)**:
  - The 92 DIMACS CNF encodings (`orbit_00.cnf` .. `orbit_91.cnf`) and their 92 binary DRAT UNSAT refutations (`32.71 MiB` total with exact Class-wise Double-Lex).

## Building

```bash
cd lean
lake exe cache get   # fetches precompiled Mathlib v4.36.0 oleans
lake build           # builds and kernel-checks all 10 targets + prints axioms
```

---

## New Frontier Formalizations: $C(33, 25, 5) \ge 11$ and $C(31, 21, 4) \ge 11$

Three additional zero-`sorry`, zero-`native_decide`, zero-`bv_decide` Lean 4 (v4.36.0) modules extend the formalization to two open La Jolla Covering Repository lower bounds (`bespokelabsai/conjecture-bench` status `"open"` as of 2026-07-23; double-checked against literature as of 2026-12-23):

| Module | Theorems / Scope | Axioms |
|---|---|---|
| `CoveringCommon.lean` | Reusable covering-design primitives: `IsCovering`, `extend_to_card`, `pad_covering`, `link_covering`, `covering_t1`, `sum_deg_eq`, `schonheim_step`, `exists_exact_deg`, `reindexFinset` | `[propext, Classical.choice, Quot.sound]` |
| `C33_25_5_Lower.lean` | **Complete pure Lean 4 proof** of $C(33, 25, 5) \ge 11$ (`CoveringDesign.C33_25_5.C33_25_5_no_covering_10`): Schönheim chain, unique `(32,24,4,7)` link (`link_32_24_4_7_unique`), and full elementary contradiction with zero SAT/DRAT dependency | `[propext, Classical.choice, Quot.sound]` |
| `C31_21_4_Reduction.lean` | **Complete Lean 4 reduction** for $C(31, 21, 4) \ge 11$: Schönheim chain, unique `(30,20,3,6)` link (`link_30_20_3_6_unique`, $K_3 \sqcup K_3 \times 5$), Class-wise Double-Lex soundness on `30 × 4` matrices (`exists_doubleLex_rep_4_30`), and end-to-end reduction (`covering10_reduces_to_canonical_ext`) | `[propext, Classical.choice, Quot.sound]` |

### Verification Boundary for the New Bounds

- **$C(33, 25, 5) \ge 11$** (`10 ≤ C(33,25,5) ≤ 12` $\to$ `11 ≤ C(33,25,5) ≤ 12`):
  - **100% Lean 4 kernel-verified** in `C33_25_5_Lower.lean` (and generalized to $\forall m \ge 2,\, C(8m+1, 6m+1, 5) \ge 11$ in `CoveringFamilies/FamilyT5.lean`), with zero external solver or DRAT proof required.
  - Independently cross-checked by 6 `drat-trim` `s VERIFIED` certificates in `../frontier_proof_tests/c33_25_5_L10/`.
- **$C(31, 21, 4) \ge 11$** (`10 ≤ C(31,21,4) ≤ 12` $\to$ `11 ≤ C(31,21,4) ≤ 12`):
  - **100% pure Lean 4 kernel-verified** in `CoveringFamilies/FamilyT4.lean` (`CoveringDesign.Families.C31_21_4_ge_11`, generalized to $\forall m \ge 3,\, C(6m+1, 4m+1, 4) \ge 11$ with zero SAT/DRAT dependency; also supersedes the SAT/DRAT proof of $C(25, 17, 4) \ge 11$ in `arXiv:2610.31696`).
  - Independently cross-checked by the Lean 4 reduction in `C31_21_4_Reduction.lean` (`covering10_reduces_to_canonical_ext`) plus 3 `drat-trim` `s VERIFIED` certificates in `../frontier_proof_tests/c31_21_4_L10/` (`phi_list.cnf` and dual-encoder `ext_000_enc{A,B}.cnf`).

---

## `CircleCovering`: Raikov's Theorem & Ju–Varga Circle Covering (`AddCircle T`)

A self-contained, Mathlib-v4.36.0-based Lean 4 library (**2,372 lines**, 0 errors, 0 warnings, zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom `axiom`). It formalizes:

1. **Raikov's sumset measure inequality on `AddCircle T` (1939)** — confirmed missing from Mathlib v4.36.0 (`rg` finds zero occurrences of `Raikov`/`Kneser` in Mathlib) — proved via Dyson's $e$-transform (1945), $L^1$ translation continuity, Tonelli, and IVT, together with the iterated $r$-fold theorem `AddCircle.raikov_fin_sum`.
2. **Dilation measure, Lebesgue density expansion, and preimage level sets** on `AddCircle T`.
3. **Ju–Varga circle covering theorem** (Muchen Ju, `arXiv:2612.13971`, Dec 8, 2026; Dániel Varga, `hexagon:2612.05757v1`, Dec 22, 2026), together with:
   - an **asymmetric general-dilate extension** (`generalized_ju_varga_covering`, `ju_varga_covering_general_dilate`), and
   - a **sharp $r$-fold generalization** (`rfold_circle_covering`: for $r \ge 2$, $\mu(A) > T/(r+2)$, $\varepsilon_j \in \{\pm 1\}$, $|k| \ge 2$, $\sum_{j=0}^{r-1} \varepsilon_j A + k A = \mathrm{AddCircle}\ T$).
4. **Sharpness theorems** on `AddCircle T` (`openQuarterArc T` at $T/4$ and `openArc T r` at $T/(r+2)$) and discrete Kravitz-set lower bounds in `ZMod p`.

### Modules & Headline Theorems

| Module | Lines | Headline Theorems | Axioms |
|---|---:|---|---|
| `CircleCovering.lean` | 26 | Root module re-exporting `Raikov`, `Dilation`, `JuVarga`, `Sharpness` | — |
| `CircleCovering/Raikov.lean` | 653 | `AddCircle.raikov_exists_measurable_subset`, `AddCircle.raikov_measure_add`, `AddCircle.raikov_inner_measure_add`, `AddCircle.raikov_fin_sum` | `[propext, Classical.choice, Quot.sound]` |
| `CircleCovering/Dilation.lean` | 566 | `AddCircle.tendsto_volume_nsmul_image`, `AddCircle.sum_volume_levelSet` | `[propext, Classical.choice, Quot.sound]` |
| `CircleCovering/JuVarga.lean` | 708 | `AddCircle.generalized_ju_varga_covering`, `AddCircle.ju_varga_covering_general_dilate`, `AddCircle.ju_varga_covering_circle`, `AddCircle.rfold_circle_covering`, `AddCircle.rfold_circle_covering_unit` | `[propext, Classical.choice, Quot.sound]` |
| `CircleCovering/Sharpness.lean` | 419 | `AddCircle.volume_openQuarterArc`, `AddCircle.openQuarterArc_misses_half`, `AddCircle.volume_openArc`, `AddCircle.openArc_rfold_sub_two_misses`, `AddCircle.openArc_rfold_add_two_misses_zero`, `kravitz_zmod_lower_bound`, `kravitz_rfold_zmod_lower_bound` | `[propext, Classical.choice, Quot.sound]` |

### Axiom Audit Summary

All 18 headline theorems listed above were audited via `lake env lean --stdin` (`#print axioms`) after `lake build`: each depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## `CoveringFamilies`: Sharp Infinite Families of Covering-Design Lower Bounds

A pure Lean 4 (v4.36.0) / Mathlib-v4.36.0 library (**3,240 lines**, 0 errors, zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom `axiom`, zero non-module-import warnings) proving:

1. **Unified Link Classification (`unique_link_structure`)**: for all $r \ge 6$ and $m \ge 1$, every $((2r-6)m, (2r-8)m, r-3, r)$-covering with minimum degree $\ge r-2$ decomposes uniquely into $r-6$ singleton-miss classes of size $2m$ and $K_3 \sqcup K_3$ of edge multiplicity $m$.
2. **Family I ($t = 4$)**: $\forall m \ge 3,\; C(6m+1, 4m+1, 4) \ge 11$ (beating Schönheim $9$ by $+2$), upgrading `ljcr-c-31-21-4` ($C(31,21,4) \ge 11$) and `arXiv:2610.31696`'s $C(25,17,4) \ge 11$ from SAT/DRAT to pure Lean 4. Sharp at $m = 2$ ($C(13,9,4) \le 10$).
3. **Family II ($t = 5$)**: $\forall m \ge 2,\; C(8m+1, 6m+1, 5) \ge 11$ (beating Schönheim $10$ by $+1$), generalizing `ljcr-c-33-25-5` ($C(33,25,5) \ge 11$). Sharp at $m = 1$ ($C(9,7,5) \le 9 \le 10$).
4. **Family III ($t = 6$)**: $\forall m \ge 2,\; C(10m+1, 8m+1, 6) \ge 11$ (beating Schönheim $10$ by $+1$), including $C(21,17,6) \ge 11$, $C(31,25,6) \ge 11$, and $C(41,33,6) \ge 11$. Sharp at $m = 1$ ($C(11,9,6) \le 10$).
5. **Sharpness witnesses**: conceptual (no brute-force `powersetCard`, no `native_decide`) proofs of the exact threshold upper bounds for all three families.

### Modules & Headline Theorems

| Module | Lines | Headline Theorems | Axioms |
|---|---:|---|---|
| `CoveringFamilies.lean` | 22 | Root module re-exporting `LinkClassification`, `FamilyT4`, `FamilyT5`, `FamilyT6`, `Sharpness` | — |
| `CoveringFamilies/LinkClassification.lean` | 1,045 | `weighted_no_three_matching_unique`, `unique_link_structure` | `[propext, Classical.choice, Quot.sound]` |
| `CoveringFamilies/FamilyT4.lean` | 702 | `covering_lb_11_t4`, `C19_13_4_ge_11`, `C25_17_4_ge_11`, `C31_21_4_ge_11`, `C37_25_4_ge_11` | `[propext, Classical.choice, Quot.sound]` |
| `CoveringFamilies/FamilyT5.lean` | 759 | `covering_lb_11_t5`, `C17_13_5_ge_11`, `C25_19_5_ge_11`, `C33_25_5_ge_11`, `C41_31_5_ge_11` | `[propext, Classical.choice, Quot.sound]` |
| `CoveringFamilies/FamilyT6.lean` | 381 | `covering_lb_11_t6`, `C21_17_6_ge_11`, `C31_25_6_ge_11`, `C41_33_6_ge_11` | `[propext, Classical.choice, Quot.sound]` |
| `CoveringFamilies/Sharpness.lean` | 331 | `C13_9_4_covering_10`, `C9_7_5_covering_9`, `C9_7_5_covering_10`, `C11_9_6_covering_10` | `[propext, Classical.choice, Quot.sound]` |

### Axiom Audit Summary

All 20 headline theorems listed above (in namespace `CoveringDesign.Families`) were audited via `lake env lean --stdin` (`#print axioms`) after full `lake build` (all 10 targets, 5,563 jobs): every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

