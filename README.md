# Formal DRAT-Verified Proof of $C(18, 11, 3) = 10$ & Open Math Frontier Search Engine

This repository contains:
1. **`proof_c18_11_3/` — Complete DRAT-Verified Proof Closing `ljcr-c-18-11-3` ($C(18, 11, 3) = 10$)**:
   Resolves the open covering design problem $9 \le C(18, 11, 3) \le 10$ from Dan Gordon's [La Jolla Covering Repository](https://ljcr.dmgordon.org/cover/show_cover.php?v=18&k=11&t=3) and [`bespokelabsai/conjecture-bench`](https://github.com/bespokelabsai/conjecture-bench) (`problems/families/ljcr-covering-designs/records.json`).
   - **Lower bound ($C(18, 11, 3) > 9$)**: Certified by exact $S_5 \times S_{17}$ canonical derived-design decomposition (**92 canonical top-half orbits**, cross-checked by independent C++ backtracking and Python Bron-Kerbosch maximal-clique enumerators) + **92/92 binary DRAT refutations** (`294.54 MiB` total) independently verified (`s VERIFIED`) by `drat-trim`.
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
g++ -O3 -std=c++20 proof_c18_11_3/enum_top5.cpp -o /tmp/enum_top5 && /tmp/enum_top5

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
