# ConjectureBench Claimed-Result Submission Template (`ljcr-c-18-11-3`)

Submit at: `https://github.com/bespokelabsai/conjecture-bench/issues/new?template=claimed-result.yml`

- **Title**: `[Claim] ljcr-c-18-11-3: Exact value C(18, 11, 3) = 10 proved via 92-orbit canonical decomposition and drat-trim verified DRAT certificates`
- **Problem ID**: `ljcr-c-18-11-3`
- **Problem link**: `https://github.com/bespokelabsai/conjecture-bench/blob/main/problems/families/ljcr-covering-designs/records.json`
- **Result type**: `Proof`
- **Claim summary**:
  We prove that `C(18, 11, 3) = 10`, closing the open gap `9 <= C(18, 11, 3) <= 10` listed in the La Jolla Covering Repository. Suppose a 9-block covering of all 816 triples of `{1,...,18}` by 11-element blocks existed. Elementary derived-design degree counting shows every point has replication `r_p >= 5` (hence at least 9 points have `r_p = 5`) and every pair has co-occurrence `lambda(p, q) >= 2`. Anchoring a degree-5 point to blocks `B_0..B_4` yields a 17-column pairwise-intersecting family in `P({0..4})` with uniform block degree 10; quotienting by the full top-half symmetry group `S_5 x S_17` collapses the top `5 x 18` submatrix to **exactly 92 canonical orbits** (cross-checked by two independent enumerators in C++ and Python). Each of the 92 bottom-half `4 x 17` completion problems (with provably sound class-wise Double-Lex symmetry breaking) is refuted by CaDiCaL 1.7.4 with a binary DRAT proof (`294.54 MiB` total across 92 certificates), and all 92/92 DRAT proofs pass `drat-trim` (`s VERIFIED`). Positive end-to-end sanity checks on the identical encoder confirm `SATISFIABLE` for `b = 10, uncovered = 0` (yielding a verified 10-block covering) and `SATISFIABLE` for `b = 9, uncovered <= 3` (matching our explicit 9-block near-covering with only 3 uncovered triples).
- **Durable result artifact**: `https://github.com/FromPxyTermux/c18-11-3-drat-proof`
- **External validation or publication status**:
  All 92 subproblem refutations are machine-checked (`92/92 s VERIFIED`) using the independent formal SAT proof checker `drat-trim` (`https://github.com/marijnheule/drat-trim`), and top-half orbit completeness is cross-checked by two independent implementations (C++20 backtracking `enum_top5.cpp` and Python Bron-Kerbosch maximal-clique enumeration `prove_and_verify_c18_11_3.py`).
