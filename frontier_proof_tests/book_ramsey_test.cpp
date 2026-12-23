// Exhaustive 1-block & 2-block circulant scanner + multi-threaded general Tabu/SA solver
// for open Book Ramsey numbers:
//   R(B_4, B_10) on K_28 (known open: 28 <= R <= 29)
//   R(B_5, B_10) on K_30 (known open: 30 <= R <= 31)
//
// Red graph G (bit 1) avoids B_m (red edge with >= m common red neighbors).
// Blue graph ~G (bit 0) avoids B_n (blue edge with >= n common blue neighbors).

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

static inline int book_violation_graph(int N, const std::vector<uint64_t>& adj, int m, int n, uint64_t all_mask) {
    int viol = 0;
    for (int u = 0; u < N; ++u) {
        uint64_t ru = adj[u];
        uint64_t bu = (~ru) & all_mask & ~(1ULL << u);
        for (int v = u + 1; v < N; ++v) {
            if ((ru >> v) & 1ULL) {
                int cn = __builtin_popcountll(ru & adj[v]);
                if (cn >= m) viol += (cn - m + 1);
            } else {
                uint64_t bv = (~adj[v]) & all_mask & ~(1ULL << v);
                int cn = __builtin_popcountll(bu & bv);
                if (cn >= n) viol += (cn - n + 1);
            }
        }
    }
    return viol;
}

static void write_witness(const std::string& path, int N, const std::vector<uint64_t>& adj, int m, int n, const std::string& tag) {
    std::ofstream f(path);
    f << "{\n  \"tag\": \"" << tag << "\",\n  \"N\": " << N << ",\n  \"m\": " << m << ",\n  \"n\": " << n << ",\n  \"adj_hex\": [\n";
    for (int i = 0; i < N; ++i) {
        f << "    \"" << std::hex << adj[i] << std::dec << "\"" << (i + 1 < N ? "," : "") << "\n";
    }
    f << "  ]\n}\n";
}

// 1-block circulant on Z_N
static bool scan_1block_circulant(int N, int m, int n, const std::string& out_path, uint64_t& tested, uint64_t& passed_deg) {
    int h = N / 2;
    uint64_t total = 1ULL << h;
    uint64_t all_mask = (N == 64) ? ~0ULL : ((1ULL << N) - 1ULL);
    tested = 0;
    passed_deg = 0;
    // Also precompute orbit masks for each d=1..h
    std::vector<uint64_t> orb(h, 0);
    for (int d = 1; d <= h; ++d) {
        orb[d - 1] |= (1ULL << d) | (1ULL << (N - d));
    }
    for (uint64_t s = 0; s < total; ++s) {
        ++tested;
        uint64_t row0 = 0;
        for (int i = 0; i < h; ++i) {
            if ((s >> i) & 1ULL) row0 |= orb[i];
        }
        int deg_r = __builtin_popcountll(row0);
        int deg_b = N - 1 - deg_r;
        // Sound necessary condition:
        // Wait: if deg_r < m, red B_m impossible; if deg_b < n, blue B_n impossible.
        // Sum of common red neighbors over red edges <= (m-1)*deg_r? No, just check row0 directly!
        ++passed_deg;
        bool ok = true;
        uint64_t b0 = (~row0) & all_mask & ~1ULL;
        // By vertex-transitivity, only check edges (0, d) for d = 1..h!
        for (int d = 1; d <= h; ++d) {
            // Rotate row0 left by d mod N
            uint64_t rot = ((row0 << d) | (row0 >> (N - d))) & all_mask;
            if ((row0 >> d) & 1ULL) {
                if (__builtin_popcountll(row0 & rot) >= m) {
                    ok = false;
                    break;
                }
            } else {
                uint64_t brot = (~rot) & all_mask & ~(1ULL << d);
                if (__builtin_popcountll(b0 & brot) >= n) {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            std::vector<uint64_t> adj(N, 0);
            for (int u = 0; u < N; ++u) {
                adj[u] = ((row0 << u) | (row0 >> (N - u))) & all_mask;
            }
            int v = book_violation_graph(N, adj, m, n, all_mask);
            if (v == 0) {
                write_witness(out_path, N, adj, m, n, "1-block-circulant");
                return true;
            }
        }
    }
    return false;
}

// 2-block circulant on Z_k x {0, 1} (N = 2k, even):
//   A = symmetric connection set on block 0 (bitmask over d = 1..floor(k/2))
//   B = symmetric connection set on block 1 (bitmask over d = 1..floor(k/2))
//   C = arbitrary subset of Z_k (0..k-1) for edges (0,i) -- (1, i+c mod k)
//   Symmetry between block 0 and block 1 lets us require A <= B!
static bool scan_2block_circulant(int k, int m, int n, const std::string& out_path, uint64_t& pairs_ok, uint64_t& total_checked) {
    int N = 2 * k;
    int h = k / 2;
    uint32_t kmask = (1U << k) - 1U;
    uint32_t num_sym = 1U << h;
    std::vector<uint32_t> sym_row(num_sym, 0);
    std::vector<uint32_t> sym_ok;

    // Pre-filter valid symmetric connection sets A on Z_k:
    // Any edge inside block 0 has at least as many common neighbors inside block 0 as inside Z_k,
    // so A itself must be (B_m, B_n)-free on Z_k!
    for (uint32_t s = 0; s < num_sym; ++s) {
        uint32_t r0 = 0;
        for (int i = 0; i < h; ++i) {
            if ((s >> i) & 1U) {
                int d = i + 1;
                r0 |= (1U << d) | (1U << (k - d));
            }
        }
        uint32_t b0 = (~r0) & kmask & ~1U;
        bool ok = true;
        for (int d = 1; d <= h; ++d) {
            uint32_t rot = ((r0 << d) | (r0 >> (k - d))) & kmask;
            if ((r0 >> d) & 1U) {
                if (__builtin_popcount(r0 & rot) >= m) { ok = false; break; }
            } else {
                uint32_t brot = (~rot) & kmask & ~(1U << d);
                if (__builtin_popcount(b0 & brot) >= n) { ok = false; break; }
            }
        }
        sym_row[s] = r0;
        if (ok) sym_ok.push_back(r0);
    }

    // Even stronger: for a pair (A, B) with C, note that for any d in 1..h (edge inside block 0),
    //   cn_red((0,0),(0,d))  = popcount(A & rot(A,d)) + popcount(C & rot(C,d)) < m
    //   cn_blue((0,0),(0,d)) = popcount(bA & rot(bA,d)) + popcount(bC & rot(bC,d)) < n
    // So we can first precompute valid C sets for EACH fixed A independently!
    // Wait: C must satisfy the block-0 constraint for A, AND rev(C) must satisfy the block-1 constraint for B!
    // For fixed A, let candC[A] be all C in [0, 2^k) that pass the block-0 constraint for A!
    // WAIT: since block-0 has 128 choices for k=14,15, precomputing candC[i] for each valid A takes < 0.05s!
    // And notice the exact cross-edge formula for (0,0) -- (1, c) (c in 0..k-1):
    //   neighbors of (0,0) in block 0 = A, in block 1 = C
    //   neighbors of (1,c) in block 0 = rot(rev(C), c)   [since (0,i)--(1,c) iff c-i in C iff i in c - C]
    //   neighbors of (1,c) in block 1 = rot(B, c)
    // So:
    //   cn_red((0,0),(1,c))  = popcount(A & rot(revC, c)) + popcount(C & rot(B, c)) < m  (if c in C)
    //   cn_blue((0,0),(1,c)) = popcount(bA & ~rot(revC,c)) + popcount(bC & rot(bB,c)) < n (if c not in C)
    // Note also cyclic shift invariance on C: we only need C to be canonical under cyclic shift mod k (reduces 2^k by ~k!)
    // AND under dihedral reversal (mod k) — wait: A, B are symmetric so rev(A)=A, rev(B)=B, so reversing indices
    // maps C -> rev(C) while keeping A, B fixed!

    auto rot_k = [&](uint32_t x, int d) -> uint32_t {
        if (d == 0) return x;
        return ((x << d) | (x >> (k - d))) & kmask;
    };
    auto neg_k = [&](uint32_t x) -> uint32_t {
        uint32_t r = 0;
        for (int i = 0; i < k; ++i) {
            if ((x >> i) & 1U) r |= (1U << ((k - i) % k));
        }
        return r;
    };

    // Precompute canonical C (under cyclic shift and reversal, wait: for A fixed, C can be canonicalized;
    // when checking (A, B), B uses rev(C) which has the exact same autocorrelation as C! So we only need
    // to check canonical C against ALL B >= A, testing both A-block0 AND B-block1 conditions!).
    // Wait: let's check both C and neg_k(C) — actually autocorrelation popcount(C & rot(C, d)) == popcount(negC & rot(negC, d))!
    // So a C passes A iff negC passes A!
    // Wait: also swapping block 0 and block 1 swaps (A, B, C) <-> (B, A, negC). Since we check A <= B,
    // we only need canonical C under cyclic shift for each A (size ~ 2^k / k ≈ 1,200)!
    std::vector<uint32_t> neg_table(1U << k);
    std::vector<uint8_t> is_shift_canon(1U << k, 0);
    for (uint32_t c = 0; c < (1U << k); ++c) {
        neg_table[c] = neg_k(c);
        bool canon = true;
        for (int d = 1; d < k; ++d) {
            if (rot_k(c, d) < c) { canon = false; break; }
        }
        if (canon) is_shift_canon[c] = 1;
    }

    // Group valid C by their (red_auto[d], blue_auto[d])? Better: for each valid A, store list of canon C that pass A
    // AND wait: for each A, check slack[d] = m - 1 - popcount(A & rot(A, d)) >= 0 and bslack[d] = n - 1 - popcount(bA & rot(bA, d)) >= 0!
    // Also store ALL valid (non-canon? no, just canon) C that satisfy A's internal bounds.
    // Wait: does B also need to allow C's autocorrelation? Yes! Notice C's autocorrelation determines a MINIMUM allowed
    // slack for B! And if we check A <= B with canonical C, since (A, B, C) has same graph as (A, B, rot(C, t)) for ANY t,
    // restricting C to cyclic-shift canonical is 100% lossless! (And reversal maps (A, B, C) -> (A, B, negC), also lossless!)
    std::cerr << "2-block circulant Z_" << k << " x Z_2 (N=" << N << "): " << sym_ok.size() << " / " << num_sym << " valid half-blocks\n";

    // Precompute autocorr for all shift-canonical C
    std::vector<uint32_t> canon_C;
    std::vector<std::vector<uint8_t>> rc_tab, bc_tab;
    for (uint32_t c = 0; c < (1U << k); ++c) {
        if (!is_shift_canon[c]) continue;
        // Also wait: for red/blue internal bounds, C and neg(C) have identical autocorr
        // For cross edges, neg(C) gives the exact same graph as C (map (0,i)->(0,-i), (1,i)->(1,-i)),
        // because A and B are symmetric (A=-A, B=-B)!
        uint32_t mn_neg = neg_table[c];
        for (int d = 1; d < k; ++d) mn_neg = std::min(mn_neg, rot_k(neg_table[c], d));
        if (mn_neg < c) continue; // exact dihedral canonicalization mod k!
        canon_C.push_back(c);
    }
    std::cerr << "  dihedral-canonical C count: " << canon_C.size() << "\n";

    // Precompute for each sym_ok[ia] the exact set of canon_C indices passing block-0 bounds
    size_t S = sym_ok.size();
    std::vector<std::vector<uint32_t>> okC(S);
    std::vector<uint32_t> bsym(S);
    for (size_t ia = 0; ia < S; ++ia) {
        uint32_t A = sym_ok[ia];
        uint32_t bA = (~A) & kmask & ~1U;
        bsym[ia] = bA;
        int slR[16], slB[16];
        for (int d = 1; d <= h; ++d) {
            uint32_t rA = rot_k(A, d);
            uint32_t rbA = (~rA) & kmask & ~(1U << d);
            slR[d] = (m - 1) - __builtin_popcount(A & rA);
            slB[d] = (n - 1) - __builtin_popcount(bA & rbA);
        }
        // Degree feasibility: for red edge (0,0)-(0,d), cn_red = cn_in_A + popcount(C & rot(C,d)) < m.
        // Also check all C in canon_C
        for (uint32_t ci = 0; ci < canon_C.size(); ++ci) {
            uint32_t C = canon_C[ci];
            uint32_t bC = (~C) & kmask;
            bool ok = true;
            for (int d = 1; d <= h; ++d) {
                if (__builtin_popcount(C & rot_k(C, d)) > slR[d]) { ok = false; break; }
                if (__builtin_popcount(bC & rot_k(bC, d)) > slB[d]) { ok = false; break; }
            }
            if (ok) okC[ia].push_back(ci);
        }
    }

    // Also store bitmask lookup: for each B index ib and ci, whether ci passes B's internal bounds
    std::vector<std::vector<uint8_t>> pass_mat(S, std::vector<uint8_t>(canon_C.size(), 0));
    for (size_t ia = 0; ia < S; ++ia) {
        for (uint32_t ci : okC[ia]) pass_mat[ia][ci] = 1;
    }

    pairs_ok = 0;
    total_checked = 0;
    // Precompute rotated B and bB for speed
    std::vector<std::array<uint32_t, 16>> rotB(S), rotbB(S);
    for (size_t ib = 0; ib < S; ++ib) {
        for (int c = 0; c < k; ++c) {
            rotB[ib][c] = rot_k(sym_ok[ib], c);
            rotbB[ib][c] = rot_k(bsym[ib], c);
        }
    }

    // Parallelize over ia!
    std::atomic<bool> found{false};
    std::atomic<uint64_t> a_pairs{0}, a_checked{0};
    std::mutex mtx;
    std::vector<uint64_t> found_adj;
    std::atomic<size_t> next_ia{0};
    int nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) {
        ths.emplace_back([&]() {
            while (!found.load(std::memory_order_relaxed)) {
                size_t ia = next_ia.fetch_add(1);
                if (ia >= S) break;
                if (okC[ia].empty()) continue;
                uint32_t A = sym_ok[ia], bA = bsym[ia];
                uint64_t loc_pairs = 0, loc_chk = 0;
                for (size_t ib = ia; ib < S; ++ib) {
                    if (okC[ib].empty()) continue;
                    // Intersect okC[ia] with pass_mat[ib]
                    uint64_t p_hit = 0;
                    for (uint32_t ci : okC[ia]) {
                        if (!pass_mat[ib][ci]) continue;
                        ++p_hit;
                        ++loc_chk;
                        uint32_t C = canon_C[ci];
                        uint32_t bC = (~C) & kmask;
                        uint32_t nC = neg_table[C];
                        uint32_t nbC = (~nC) & kmask;
                        bool ok = true;
                        for (int c = 0; c < k; ++c) {
                            uint32_t rnC = rot_k(nC, c);
                            if ((C >> c) & 1U) {
                                int cn = __builtin_popcount(A & rnC) + __builtin_popcount(C & rotB[ib][c]);
                                if (cn >= m) { ok = false; break; }
                            } else {
                                uint32_t rnbC = (~rnC) & kmask;
                                int cn = __builtin_popcount(bA & rnbC) + __builtin_popcount(bC & rotbB[ib][c]);
                                if (cn >= n) { ok = false; break; }
                            }
                        }
                        if (ok) {
                            // Construct full N x N adjacency matrix and double-check independently!
                            uint64_t all_mask = (1ULL << N) - 1ULL;
                            std::vector<uint64_t> adj(N, 0);
                            for (int i = 0; i < k; ++i) {
                                uint64_t ra = rot_k(A, i);
                                uint64_t rc = rot_k(C, i);
                                adj[i] = ra | (rc << k);
                                uint64_t rb = rot_k(sym_ok[ib], i);
                                uint64_t rn = rot_k(nC, i);
                                adj[k + i] = rn | (rb << k);
                            }
                            if (book_violation_graph(N, adj, m, n, all_mask) == 0) {
                                std::lock_guard<std::mutex> lk(mtx);
                                if (!found.load()) {
                                    found.store(true);
                                    found_adj = adj;
                                }
                            }
                        }
                    }
                    if (p_hit) ++loc_pairs;
                }
                a_pairs.fetch_add(loc_pairs);
                a_checked.fetch_add(loc_chk);
            }
        });
    }
    for (auto& th : ths) th.join();
    pairs_ok = a_pairs.load();
    total_checked = a_checked.load();
    if (found.load()) {
        write_witness(out_path, N, found_adj, m, n, "2-block-circulant");
        return true;
    }
    return false;
}

// Fast incremental general-graph Tabu/SA search for (B_m, B_n)-free 2-coloring of K_N
static int search_general_tabu(int N, int m, int n, double time_sec, const std::string& out_path) {
    uint64_t all_mask = (1ULL << N) - 1ULL;
    int nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::atomic<int> global_best{1 << 30};
    std::atomic<bool> found{false};
    std::mutex mtx;
    std::vector<uint64_t> best_adj;
    auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds((int)(time_sec * 1000));

    auto edge_viol = [&](int is_red, int cn_red, int deg_u, int deg_v) -> int {
        if (is_red) return (cn_red >= m) ? (cn_red - m + 1) : 0;
        int cn_blue = (N - 2) - deg_u - deg_v + cn_red;
        return (cn_blue >= n) ? (cn_blue - n + 1) : 0;
    };

    std::vector<std::thread> ths;
    for (int tid = 0; tid < nthreads; ++tid) {
        ths.emplace_back([&, tid]() {
            std::mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (tid * 1315423911ULL) ^ (N * 17 + m * 31 + n));
            std::vector<uint64_t> adj(N, 0);
            int deg[64];
            int cnR[64][64];
            int ev[64][64];
            int tabu[64][64];
            std::vector<std::pair<int, int>> edges;
            for (int u = 0; u < N; ++u)
                for (int v = u + 1; v < N; ++v)
                    edges.emplace_back(u, v);

            // Target red edge probability near optimal book-Ramsey density
            double p_init = (double)(m + 1) / (double)(m + n + 2);
            if (m == 4 && n == 10) p_init = 0.28 + 0.04 * (tid % 4);
            if (m == 5 && n == 10) p_init = 0.30 + 0.04 * (tid % 4);
            std::uniform_real_distribution<double> uni(0.0, 1.0);

            int restart = 0;
            while (!found.load(std::memory_order_relaxed) && std::chrono::steady_clock::now() < deadline) {
                ++restart;
                std::fill(adj.begin(), adj.end(), 0);
                for (auto [u, v] : edges) {
                    if (uni(rng) < p_init) {
                        adj[u] |= (1ULL << v);
                        adj[v] |= (1ULL << u);
                    }
                    tabu[u][v] = 0;
                }
                for (int u = 0; u < N; ++u) deg[u] = __builtin_popcountll(adj[u]);
                int total_e = 0;
                for (int u = 0; u < N; ++u) {
                    for (int v = u + 1; v < N; ++v) {
                        int c = __builtin_popcountll(adj[u] & adj[v]);
                        cnR[u][v] = cnR[v][u] = c;
                        int is_r = (int)((adj[u] >> v) & 1ULL);
                        int val = edge_viol(is_r, c, deg[u], deg[v]);
                        ev[u][v] = ev[v][u] = val;
                        total_e += val;
                    }
                }
                int local_best = total_e;
                int no_imp = 0;
                double temp = 1.5;

                // Evaluate flip of edge (u, v) in O(N) time!
                auto flip_delta = [&](int u, int v) -> int {
                    int was_r = (int)((adj[u] >> v) & 1ULL);
                    int sign = was_r ? -1 : +1;
                    int new_du = deg[u] + sign;
                    int new_dv = deg[v] + sign;
                    int delta = edge_viol(!was_r, cnR[u][v], new_du, new_dv) - ev[u][v];
                    // Edges (u, w) for w != u, v: deg[u] changes by sign; cnR[u][w] changes by sign iff (v, w) is red!
                    // Edges (v, w) for w != u, v: deg[v] changes by sign; cnR[v][w] changes by sign iff (u, w) is red!
                    uint64_t av = adj[v];
                    uint64_t au = adj[u];
                    for (int w = 0; w < N; ++w) {
                        if (w == u || w == v) continue;
                        int uw_r = (int)((au >> w) & 1ULL);
                        int vw_r = (int)((av >> w) & 1ULL);
                        int dc_u = vw_r ? sign : 0;
                        int dc_v = uw_r ? sign : 0;
                        delta += edge_viol(uw_r, cnR[u][w] + dc_u, new_du, deg[w]) - ev[u][w];
                        delta += edge_viol(vw_r, cnR[v][w] + dc_v, new_dv, deg[w]) - ev[v][w];
                    }
                    return delta;
                };

                auto apply_flip = [&](int u, int v) {
                    int was_r = (int)((adj[u] >> v) & 1ULL);
                    int sign = was_r ? -1 : +1;
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                    deg[u] += sign;
                    deg[v] += sign;
                    uint64_t av = adj[v];
                    uint64_t au = adj[u];
                    ev[u][v] = ev[v][u] = edge_viol(!was_r, cnR[u][v], deg[u], deg[v]);
                    for (int w = 0; w < N; ++w) {
                        if (w == u || w == v) continue;
                        int uw_r = (int)((au >> w) & 1ULL);
                        int vw_r = (int)((av >> w) & 1ULL);
                        if (vw_r) { cnR[u][w] += sign; cnR[w][u] += sign; }
                        if (uw_r) { cnR[v][w] += sign; cnR[w][v] += sign; }
                        ev[u][w] = ev[w][u] = edge_viol(uw_r, cnR[u][w], deg[u], deg[w]);
                        ev[v][w] = ev[w][v] = edge_viol(vw_r, cnR[v][w], deg[v], deg[w]);
                    }
                };

                for (int step = 1; step <= 80000; ++step) {
                    if (total_e == 0) {
                        if (book_violation_graph(N, adj, m, n, all_mask) == 0) {
                            std::lock_guard<std::mutex> lk(mtx);
                            global_best.store(0);
                            best_adj = adj;
                            found.store(true);
                            write_witness(out_path, N, adj, m, n, "general-tabu");
                            return;
                        }
                    }
                    if (total_e < global_best.load(std::memory_order_relaxed)) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (total_e < global_best.load()) {
                            global_best.store(total_e);
                            best_adj = adj;
                        }
                    }
                    if ((step & 1023) == 0 && (found.load(std::memory_order_relaxed) || std::chrono::steady_clock::now() >= deadline)) break;

                    // Pick best move from a random sample + violating edges
                    int best_u = -1, best_v = -1, best_d = 1 << 30;
                    int n_cand = 0;
                    for (int ktry = 0; ktry < 28; ++ktry) {
                        auto [u, v] = edges[rng() % edges.size()];
                        if (ev[u][v] == 0 && ktry < 16) continue;
                        int d = flip_delta(u, v);
                        bool is_tabu = (tabu[u][v] > step) && (total_e + d >= local_best);
                        if (is_tabu) continue;
                        if (d < best_d) { best_d = d; best_u = u; best_v = v; ++n_cand; }
                    }
                    // Fallback: pure random edge
                    if (best_u == -1) {
                        auto [u, v] = edges[rng() % edges.size()];
                        best_u = u; best_v = v; best_d = flip_delta(u, v);
                    }

                    bool accept = (best_d <= 0) || (uni(rng) < std::exp(-best_d / std::max(0.25, temp)));
                    if (accept || best_d <= 1) {
                        apply_flip(best_u, best_v);
                        total_e += best_d;
                        tabu[best_u][best_v] = step + 8 + (rng() % 14);
                        if (total_e < local_best) {
                            local_best = total_e;
                            no_imp = 0;
                        } else {
                            ++no_imp;
                        }
                    } else {
                        ++no_imp;
                    }
                    temp *= 0.9999;
                    if (no_imp > 6000) break;
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    if (global_best.load() > 0 && !best_adj.empty()) {
        write_witness(out_path + ".near.json", N, best_adj, m, n, "near-witness-e" + std::to_string(global_best.load()));
    }
    return global_best.load();
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " N m n out_prefix [tabu_sec]\n";
        return 1;
    }
    int N = std::stoi(argv[1]);
    int m = std::stoi(argv[2]);
    int n = std::stoi(argv[3]);
    std::string prefix = argv[4];
    double tabu_sec = (argc >= 6) ? std::stod(argv[5]) : 25.0;

    std::cout << "=== Book Ramsey Probe: K_" << N << " avoiding (B_" << m << ", B_" << n << ") ===\n";

    // 1. Exhaustive 1-block circulant
    auto t0 = std::chrono::steady_clock::now();
    uint64_t t1 = 0, p1 = 0;
    bool f1 = scan_1block_circulant(N, m, n, prefix + "_1blk_witness.json", t1, p1);
    double dt1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "1-block circulant Z_" << N << ": tested=" << t1 << " found=" << (f1 ? "YES" : "NO") << " (" << dt1 << "s)\n";

    // 2. Exhaustive 2-block circulant (if N even)
    if (N % 2 == 0) {
        auto t2 = std::chrono::steady_clock::now();
        uint64_t pok = 0, tchk = 0;
        bool f2 = scan_2block_circulant(N / 2, m, n, prefix + "_2blk_witness.json", pok, tchk);
        double dt2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t2).count();
        std::cout << "2-block circulant Z_" << (N / 2) << "xZ_2: valid_AB_pairs=" << pok
                  << " checked_dihedral_configs=" << tchk
                  << " found=" << (f2 ? "YES" : "NO") << " (" << dt2 << "s)\n";
        if (f2) return 0;
    }
    if (f1) return 0;

    // 3. General multi-threaded Tabu/SA search
    if (tabu_sec > 0) {
        auto t3 = std::chrono::steady_clock::now();
        int best_e = search_general_tabu(N, m, n, tabu_sec, prefix + "_gen_witness.json");
        double dt3 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t3).count();
        std::cout << "General Tabu/SA (" << dt3 << "s): best_book_violation=" << best_e << "\n";
    }
    return 0;
}
