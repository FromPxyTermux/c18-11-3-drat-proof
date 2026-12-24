# Formal DRAT-Verified Proof of $C(18, 11, 3) = 10$ & Open Math Frontier Search Engine

This repository contains:
1. **`proof_c18_11_3/` — Complete DRAT-Verified Proof Closing `ljcr-c-18-11-3` ($C(18, 11, 3) = 10$)**:
   Resolves the open covering design problem $9 \le C(18, 11, 3) \le 10$ from Dan Gordon's [La Jolla Covering Repository](https://ljcr.dmgordon.org/cover/show_cover.php?v=18&k=11&t=3) and [`bespokelabsai/conjecture-bench`](https://github.com/bespokelabsai/conjecture-bench) (`problems/families/ljcr-covering-designs/records.json`).
   - **Lower bound ($C(18, 11, 3) > 9$)**: Certified by exact $S_5 \times S_{17}$ canonical derived-design decomposition (**92 canonical top-half orbits**, cross-checked by independent C++ backtracking and Python Bron-Kerbosch maximal-clique enumerators) + **92/92 binary DRAT refutations** (`32.71 MiB` total with exact Class-wise Double-Lex; earlier weakened-lex run was `294.54 MiB`) independently verified (`s VERIFIED`) by `drat-trim`.
   - **Upper bound ($C(18, 11, 3) \le 10$)**: Explicit 10-block $(18, 11, 3)$-covering covering all $\binom{18}{3} = 816$ triples (`0` uncovered), plus an extremal 9-block near-covering leaving only **`3` uncovered triples** (`[2,14,16]`, `[10,14,16]`, `[14,16,18]`).
2. **`frontier_mcp/` — Multi-Threaded C++20 Combinatorial Frontier Search Engine & MCP Server**:
   - Upgrades `frontier_engine.cpp` (`-O3 -std=c++20 -march=native -pthread`) with cyclic/block-circulant group symmetry seeding, conflict-directed Tabu search, Ryser $2 \times 2$ degree-preserving matrix switches, 9-bit SOS-DP exact 4-column LNS re-synthesis, and upper-bound-capped Clique-Tabu ILS.
   - Reduces `ramsey-r-3-10` ($R(3, 10)$ on $K_{40}$) violating monochromatic cliques from `27` down to **`9`** (`9` red $K_3$, `0` blue $K_{10}$).

---

## Proof Summary for $C(18, 11, 3) = 10$

Suppose $\mathcal{B} = \{B_0, \dots, B_8\}$ were a 9-block covering of all 816 triples of $V = \{1, \dots, 18\}$ with $|B_j| = 11$.

1. **Lemma 1 (Point Replication $r_p \ge 5$)**:
   Fix any point $p \in V$ lying in $r = r_p$ blocks $F_p$. For each $q \in V \setminus \{p\}$ (17 points), let $S_q = \{j \in F_p : q \in B_j\}$. Each block in $F_p$ holds 10 other points ($\sum_{q \neq p} |S_q| = 10 r$), and covering $\{p, q, s\}$ forces $S_q \cap S_s \neq \emptyset$ for all distinct $q, s \neq p$.
   - $|S_q| \le 1$ forces one block to hold all 17 other points ($> 10$), impossible; hence $|S_q| \ge 2$.
   - $r \le 3 \implies 34 \le \sum |S_q| = 10 r \le 30$, contradiction.
   - $r = 4 \implies n_2 + n_3 + n_4 = 17$ and $2 n_2 + 3 n_3 + 4 n_4 = 40 \implies n_2 = 11 + n_4 \ge 11$. Pairwise-intersecting 2-subsets of a 4-set form either a star (center degree $\ge 11 > 10$) or a triangle on 3 blocks (fourth block degree $\le 17 - 11 = 6 < 10$), contradiction.
   - Thus $r_p \ge 5$ for all $p \in V$. Since $\sum_{p=1}^{18} r_p = 99 = 18 \cdot 5 + 9$, at least 9 points satisfy $r_p = 5$.

2. **Lemma 2 (Pairwise Co-occurrence $\lambda(p, q) \ge 2$)**:
   Immediate from $|S_q| = \lambda(p, q) \ge 2$ (one common block holds only $11 - 2 = 9 < 16$ remaining points).

3. **Exact $S_5 \times S_{17}$ Canonical Top-Half Decomposition (92 Orbits)**:
   Anchor a point $p_0$ with $r_{p_0} = 5$ to blocks $B_0, \dots, B_4$. Up to $S_5 \times S_{17}$ (order $120 \times 17! \approx 4.27 \times 10^{16}$), there are **exactly 92 non-isomorphic top-half multisets** $(S_1, \dots, S_{17})$ of pairwise-intersecting subsets of $\{0,1,2,3,4\}$ with $|S_q| \ge 2$ and uniform block degree $(10,10,10,10,10)$.

4. **Class-wise Double-Lex & 92/92 DRAT Refutations**:
   For each fixed canonical top half $S$, the bottom $4 \times 17$ matrix $Y$ ($B_5..B_8$ on $V \setminus \{p_0\}$) is invariant under $G_S = S_4 \times \prod_k S_{|C_k|}$ (row permutations of $B_5..B_8$ and column permutations within identical top-column classes $C_k$). Maximizing the 68-bit row-major integer $\Phi(Y)$ over $\text{Orbit}_{G_S}(Y)$ proves every orbit contains a matrix satisfying $B_5 \ge_{\text{lex}} B_6 \ge_{\text{lex}} B_7 \ge_{\text{lex}} B_8$ and $\text{col}(q) \ge_{\text{lex}} \text{col}(q+1)$ whenever $S_q = S_{q+1}$.
   All 92 DIMACS formulas (`proof_c18_11_3/cnfs/orbit_00.cnf` .. `orbit_91.cnf`) are refuted by CaDiCaL 1.7.4 and verified (`s VERIFIED`) by `drat-trim`.

---

## Reproducing the Full Proof & `drat-trim` Verification

Requirements: Python 3.10+, `pip install python-sat`, `g++` (C++20), `cadical`, and [`drat-trim`](https://github.com/marijnheule/drat-trim).

```bash
# 1. Optional: re-run the C++20 S_5 x S_17 canonical orbit enumerator (~1.2s)
g++ -O3 -std=c++20 proof_c18_11_3/enum_top5.cpp -o /tmp/enum_top5 && /tmp/enum_top5 /tmp/top5_orbits.txt

# 2. Run the 3-layer verification pipeline (~6 min on 2 cores, faster on more cores):
#    - Layer 1: Independent pure-Python Bron-Kerbosch enumeration cross-check (92 orbits)
#    - Layer 2: Positive SAT sanity checks (b=9 uncovered<=3 SAT; b=10 uncovered==0 SAT)
#    - Layer 3: CaDiCaL binary DRAT generation + drat-trim formal verification on all 92 orbits
python3 -u proof_c18_11_3/prove_and_verify_c18_11_3.py
```

---

## Repository Layout

- `proof_c18_11_3/enum_top5.cpp` — C++20 $S_5 \times S_{17}$ canonical top-half enumerator.
- `proof_c18_11_3/prove_and_verify_c18_11_3.py` — End-to-end independent cross-check, sanity checker, DRAT generator, and `drat-trim` verifier.
- `proof_c18_11_3/top5_orbits.txt` — All 92 canonical 17-column 5-bit mask sequences.
- `proof_c18_11_3/cnfs/orbit_00.cnf` .. `orbit_91.cnf` — All 92 standalone DIMACS CNF formulas.
- `proof_c18_11_3/certificate_summary.json` & `SHA256SUMS.drat.txt` — Per-orbit timing/size metrics, verified 10-block optimal design, and SHA-256 checksums of all 92 `.cnf` and `.drat` files.
- `frontier_mcp/frontier_engine.cpp` & `server.py` — Upgraded C++20 multi-threaded frontier search engine and MCP server, plus verified witnesses in `frontier_mcp/witnesses/`.
- `CONJECTURE_BENCH_CLAIM.md` — Ready-to-submit `bespokelabsai/conjecture-bench` claimed-result form entries.
- `lean/` — Lean 4 (v4.36.0) kernel-verified formalizations (10 targets, zero `sorry`/`native_decide`/`bv_decide`, standard axioms only), including the self-contained `CircleCovering` and `CoveringFamilies` libraries.
- `frontier_proof_tests/` — Open-problem lower-bound proofs, DRAT certificates, completeness/control checks, and exploratory searches.

---

## New Open-Problem Results (Verified 2026-12-23)

All targets below were cross-checked against `bespokelabsai/conjecture-bench`, `arXiv:2610.31696`, Brouwer's tables, and recent 2026 literature to exclude already-solved problems.

1. **$C(33, 25, 5) \ge 11$** (`ljcr-c-33-25-5`: `10 ≤ C(33,25,5) ≤ 12` $\to$ `11 ≤ C(33,25,5) ≤ 12`):
   - **Pure Lean 4 kernel-verified proof**: [`lean/C33_25_5_Lower.lean`](lean/C33_25_5_Lower.lean) (`C33_25_5_no_covering_10`, axioms `[propext, Classical.choice, Quot.sound]`, zero SAT/DRAT dependency).
   - **Independent DRAT cross-check**: dual-encoder `Phi_ext` (`ext_000_enc{A,B}.cnf`) plus 4 Tutte–Berge link-completeness templates (`u0_5_1`, `u0_3_2_1`, `u1_3_1_1`, `u0_3_3_blocked`), all 6 `s VERIFIED` by `drat-trim` (plus unblocked negative control `SAT`).
2. **$C(31, 21, 4) \ge 11$** (`ljcr-c-31-21-4`: `10 ≤ C(31,21,4) ≤ 12` $\to$ `11 ≤ C(31,21,4) ≤ 12`):
   - **Pure Lean 4 kernel-verified proof**: [`lean/CoveringFamilies/FamilyT4.lean`](lean/CoveringFamilies/FamilyT4.lean) (`C31_21_4_ge_11`, generalized to $\forall m \ge 3,\, C(6m+1, 4m+1, 4) \ge 11$, axioms `[propext, Classical.choice, Quot.sound]`, zero SAT/DRAT dependency; also supersedes `arXiv:2610.31696`'s SAT/DRAT proof of $C(25, 17, 4) \ge 11$).
   - **Independent Lean reduction + DRAT cross-check**: [`lean/C31_21_4_Reduction.lean`](lean/C31_21_4_Reduction.lean) (`link_30_20_3_6_unique`, `exists_doubleLex_rep_4_30`, `covering10_reduces_to_canonical_ext`) plus zero-trust `phi_list.cnf` (`27,230` vars, `83,445` clauses, empty-list negative control `SAT`) and dual-encoder `ext_000_enc{A,B}.cnf`, all 3 `s VERIFIED` by `drat-trim`.
3. **Reproducing checks** (`frontier_proof_tests/`):
   - Binary `.drat` proofs and compiled C++ binaries are `.gitignore`d; `.cnf` formulas, source code, JSON summaries, and `SHA256SUMS.txt` are committed. Run `python3 frontier_proof_tests/verify_all.py` to check Schönheim arithmetic, committed `.cnf` SHA-256 checksums, controls, and witnesses, or pass `--regenerate-drat` to regenerate and `drat-trim`-verify all 9 `.drat` certificates.
4. **Exploratory boundary results (no new bound claimed)**:
   - `L = 11` probes (`probe_L11.py`): both `C(31,21,4)` and `C(33,25,5)` timed out at 60s.
   - `C(24,16,4)` link `(23,15,3,7)` (`enum_links.cpp`): timed out at 60s at level `4/7` (`12,094` canonical partial states).
   - Book Ramsey (`book_ramsey_test.cpp`): `R(B_4,B_10)` on $K_{28}$ best violation **`49`** (`red=29, blue=20`); `R(B_5,B_10)` on $K_{30}$ best violation **`54`** (`red=33, blue=21`).
   - `cb-0102` (`test_cb0102.cpp`): `37,665,000` states evaluated across `n=6..26`, max EG deficit **`0`** (no counterexample found).

---

## `lean/CircleCovering/` — Raikov's Theorem & Ju–Varga Circle Covering (Lean 4 / Mathlib v4.36.0)

A self-contained, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-`bv_decide`, zero-custom-`axiom` Lean 4 library (2,372 lines across 5 files; all 18 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`).

- **`Raikov.lean`**: Formalizes Raikov's sumset measure inequality on `AddCircle T` (1939 — absent from Mathlib v4.36.0) via Dyson's $e$-transform (1945), $L^1$ translation continuity, Tonelli, and IVT, plus the iterated $r$-fold theorem `AddCircle.raikov_fin_sum`.
- **`Dilation.lean`**: Dilate-image measurability, Lebesgue density expansion `AddCircle.tendsto_volume_nsmul_image` ($\mu(m \cdot A) \to T$), and preimage level-set double counting `AddCircle.sum_volume_levelSet`.
- **`JuVarga.lean`**: Formalizes the Ju–Varga circle covering theorem (Muchen Ju, `arXiv:2612.13971`, Dec 8, 2026; Dániel Varga, `hexagon:2612.05757v1`, Dec 22, 2026), its asymmetric general-dilate extension (`AddCircle.generalized_ju_varga_covering`, `AddCircle.ju_varga_covering_general_dilate`), and a sharp **$r$-fold generalization** (`AddCircle.rfold_circle_covering`: for $r \ge 2$, $\mu(A) > T/(r+2)$, $\varepsilon_j \in \{\pm 1\}$, $|k| \ge 2$, $\sum_{j=0}^{r-1} \varepsilon_j A + k A = \mathrm{AddCircle}\ T$).
- **`Sharpness.lean`**: Sharpness at $T/4$ (`openQuarterArc T`) and $T/(r+2)$ (`openArc T r`), plus matching discrete Kravitz-set lower bounds `kravitz_zmod_lower_bound` and `kravitz_rfold_zmod_lower_bound` in `ZMod p`.

See [`lean/README.md`](lean/README.md) for the full theorem table and axiom audit.

---

## `lean/CoveringFamilies/` — Sharp Infinite Covering-Design Lower-Bound Families (Lean 4)

A pure Lean 4 (v4.36.0) library (3,240 lines across 6 files; zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom `axiom`; all 20 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`):

- **`LinkClassification.lean`**: Unified structural classification (`unique_link_structure`) for all $r \ge 6, m \ge 1$ of every $((2r-6)m, (2r-8)m, r-3, r)$-covering with minimum degree $\ge r-2$ into $r-6$ singleton-miss classes of size $2m$ plus $K_3 \sqcup K_3$ of multiplicity $m$.
- **`FamilyT4.lean`**: $\forall m \ge 3,\; C(6m+1, 4m+1, 4) \ge 11$ (beats Schönheim $9$ by $+2$), including pure Lean 4 proofs of $C(19,13,4) \ge 11$, $C(25,17,4) \ge 11$, $C(31,21,4) \ge 11$, and $C(37,25,4) \ge 11$.
- **`FamilyT5.lean`**: $\forall m \ge 2,\; C(8m+1, 6m+1, 5) \ge 11$ (beats Schönheim $10$ by $+1$), generalizing $C(33,25,5) \ge 11$ and covering $C(17,13,5)$, $C(25,19,5)$, $C(41,31,5)$.
- **`FamilyT6.lean`**: $\forall m \ge 2,\; C(10m+1, 8m+1, 6) \ge 11$ (beats Schönheim $10$ by $+1$), covering $C(21,17,6)$, $C(31,25,6)$, $C(41,33,6)$.
- **`Sharpness.lean`**: Conceptual threshold sharpness witnesses $C(13,9,4) \le 10$, $C(9,7,5) \le 9 \le 10$, and $C(11,9,6) \le 10$.

See [`lean/README.md`](lean/README.md) for module details, line counts, and the 20-theorem axiom audit.

