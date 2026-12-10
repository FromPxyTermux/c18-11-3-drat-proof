#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <regex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace std;

// Fast xorshift64* PRNG
struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next() {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        return s * 0x2545F4914F6CDD1DULL;
    }
    inline uint32_t rand_int(uint32_t n) {
        return static_cast<uint32_t>((next() >> 32) % n);
    }
    inline double rand_double() {
        return (next() >> 11) * (1.0 / 9007199254740992.0);
    }
};

// ============================================================================
// 1. Covering Design C(v, k, t) search for M blocks (target M = best_known - 1)
//    Upgraded with:
//    - Cyclic / Abelian 2-Orbit Group Symmetry seeding + Schonheim-balanced column degrees
//    - Conflict-Directed Tabu Search on active uncovered t-subsets + critical-cover tie-breaking
//    - Ryser 2x2 degree-preserving matrix switches
//    - Exact 4-Column SOS-DP Branch-and-Bound LNS Repair (for t=3, M<=12, v<=32)
//    - Multi-threaded execution across available hardware cores
// ============================================================================
void generate_subsets(int v, int t, int idx, int start, uint64_t mask, vector<uint64_t>& out) {
    if (idx == t) {
        out.push_back(mask);
        return;
    }
    for (int i = start; i <= v - (t - idx); ++i) {
        generate_subsets(v, t, idx + 1, i + 1, mask | (1ULL << i), out);
    }
}

// Exact 4-column re-synthesis using M-bit SOS DP (for t == 3, M <= 12)
int exact_4col_sos_repair(int v, int M, vector<uint64_t>& blocks, array<int, 4> cols) {
    const int num_masks = 1 << M;
    const uint32_t full_m = num_masks - 1;
    uint64_t rem_mask = (1ULL << cols[0]) | (1ULL << cols[1]) | (1ULL << cols[2]) | (1ULL << cols[3]);

    vector<int> fixed_elems;
    fixed_elems.reserve(v - 4);
    vector<uint32_t> col_blk(v, 0);
    for (int e = 0; e < v; ++e) {
        uint32_t cm = 0;
        for (int b = 0; b < M; ++b) {
            if ((blocks[b] >> e) & 1ULL) cm |= (1u << b);
        }
        col_blk[e] = cm;
        if (!((rem_mask >> e) & 1ULL)) fixed_elems.push_back(e);
    }
    const int nf = static_cast<int>(fixed_elems.size());

    vector<int> need(M, 0);
    for (int b = 0; b < M; ++b) {
        need[b] = __builtin_popcountll(blocks[b] & rem_mask);
    }

    int base_uncov = 0;
    vector<int> sos_pairs(num_masks, 0);
    for (int i = 0; i < nf; ++i) {
        uint32_t ci = col_blk[fixed_elems[i]];
        for (int j = i + 1; j < nf; ++j) {
            uint32_t pij = ci & col_blk[fixed_elems[j]];
            sos_pairs[pij]++;
            for (int l = j + 1; l < nf; ++l) {
                if ((pij & col_blk[fixed_elems[l]]) == 0) ++base_uncov;
            }
        }
    }
    for (int bit = 0; bit < M; ++bit) {
        for (int mask = 0; mask < num_masks; ++mask) {
            if (mask & (1 << bit)) sos_pairs[mask] += sos_pairs[mask ^ (1 << bit)];
        }
    }
    vector<int> fixed_pair_uncov(num_masks);
    for (int m = 0; m < num_masks; ++m) fixed_pair_uncov[m] = sos_pairs[(~m) & full_m];

    vector<int> sos_single(num_masks, 0);
    for (int i = 0; i < nf; ++i) sos_single[col_blk[fixed_elems[i]]]++;
    for (int bit = 0; bit < M; ++bit) {
        for (int mask = 0; mask < num_masks; ++mask) {
            if (mask & (1 << bit)) sos_single[mask] += sos_single[mask ^ (1 << bit)];
        }
    }
    vector<int> fixed_single_uncov(num_masks);
    for (int m = 0; m < num_masks; ++m) fixed_single_uncov[m] = sos_single[(~m) & full_m];

    uint32_t best_m[4] = {col_blk[cols[0]], col_blk[cols[1]], col_blk[cols[2]], col_blk[cols[3]]};
    auto eval_4 = [&](uint32_t m0, uint32_t m1, uint32_t m2, uint32_t m3) {
        int u = base_uncov + fixed_pair_uncov[m0] + fixed_pair_uncov[m1]
              + fixed_pair_uncov[m2] + fixed_pair_uncov[m3];
        u += fixed_single_uncov[m0 & m1] + fixed_single_uncov[m0 & m2] + fixed_single_uncov[m0 & m3]
           + fixed_single_uncov[m1 & m2] + fixed_single_uncov[m1 & m3] + fixed_single_uncov[m2 & m3];
        if ((m0 & m1 & m2) == 0) ++u;
        if ((m0 & m1 & m3) == 0) ++u;
        if ((m0 & m2 & m3) == 0) ++u;
        if ((m1 & m2 & m3) == 0) ++u;
        return u;
    };
    int best_u = eval_4(best_m[0], best_m[1], best_m[2], best_m[3]);
    if (base_uncov >= best_u) return best_u;

    int avg_deg_lo = max(1, (M * (nf > 0 ? 1 : 0) > 0) ? (M / 3) : 1);
    (void)avg_deg_lo;
    uint32_t must1_0 = 0, allow1_0 = 0;
    for (int b = 0; b < M; ++b) {
        if (need[b] == 4) must1_0 |= (1u << b);
        if (need[b] >= 1) allow1_0 |= (1u << b);
    }
    vector<uint32_t> cands0;
    for (uint32_t m0 = 0; m0 < static_cast<uint32_t>(num_masks); ++m0) {
        if ((m0 & must1_0) != must1_0 || (m0 & ~allow1_0) != 0) continue;
        if (base_uncov + fixed_pair_uncov[m0] <= best_u) cands0.push_back(m0);
    }
    sort(cands0.rbegin(), cands0.rend());

    for (uint32_t m0 : cands0) {
        int u0 = base_uncov + fixed_pair_uncov[m0];
        if (u0 > best_u) continue;
        uint32_t must1_1 = 0, allow1_1 = 0;
        for (int b = 0; b < M; ++b) {
            int rem1 = need[b] - ((m0 >> b) & 1u);
            if (rem1 == 3) must1_1 |= (1u << b);
            if (rem1 >= 1) allow1_1 |= (1u << b);
        }
        uint32_t free1 = allow1_1 ^ must1_1;
        for (uint32_t sub1 = free1; ; sub1 = (sub1 - 1) & free1) {
            uint32_t m1 = must1_1 | sub1;
            if (m1 <= m0) {
                int u1 = u0 + fixed_pair_uncov[m1] + fixed_single_uncov[m0 & m1];
                if (u1 <= best_u) {
                    uint32_t must1_2 = 0, allow1_2 = 0;
                    for (int b = 0; b < M; ++b) {
                        int rem2 = need[b] - ((m0 >> b) & 1u) - ((m1 >> b) & 1u);
                        if (rem2 == 2) must1_2 |= (1u << b);
                        if (rem2 >= 1) allow1_2 |= (1u << b);
                    }
                    uint32_t free2 = allow1_2 ^ must1_2;
                    for (uint32_t sub2 = free2; ; sub2 = (sub2 - 1) & free2) {
                        uint32_t m2 = must1_2 | sub2;
                        if (m2 <= m1) {
                            uint32_t m3 = (allow1_2 ^ m2) | must1_2;
                            if (m3 <= m2) {
                                int u_tot = u1 + fixed_pair_uncov[m2] + fixed_pair_uncov[m3]
                                          + fixed_single_uncov[m0 & m2] + fixed_single_uncov[m0 & m3]
                                          + fixed_single_uncov[m1 & m2] + fixed_single_uncov[m1 & m3]
                                          + fixed_single_uncov[m2 & m3]
                                          + ((m0 & m1 & m2) == 0) + ((m0 & m1 & m3) == 0)
                                          + ((m0 & m2 & m3) == 0) + ((m1 & m2 & m3) == 0);
                                if (u_tot < best_u) {
                                    best_u = u_tot;
                                    best_m[0] = m0; best_m[1] = m1; best_m[2] = m2; best_m[3] = m3;
                                }
                            }
                        }
                        if (sub2 == 0) break;
                    }
                }
            }
            if (sub1 == 0) break;
        }
    }

    for (int b = 0; b < M; ++b) {
        blocks[b] &= ~rem_mask;
        for (int idx = 0; idx < 4; ++idx) {
            if ((best_m[idx] >> b) & 1u) blocks[b] |= (1ULL << cols[idx]);
        }
    }
    return best_u;
}

int run_covering_design(int v, int k, int t, int M, uint64_t max_iters, uint64_t seed) {
    if (v > 64) {
        cout << "{\"ok\":false,\"error\":\"v > 64 not supported\"}\n";
        return 1;
    }
    auto t0 = chrono::steady_clock::now();
    vector<uint64_t> t_subsets;
    generate_subsets(v, t, 0, 0, 0ULL, t_subsets);
    const int num_subsets = static_cast<int>(t_subsets.size());

    vector<vector<int>> elem_to_subsets(v);
    for (int i = 0; i < num_subsets; ++i) {
        for (int e = 0; e < v; ++e) {
            if ((t_subsets[i] >> e) & 1ULL) {
                elem_to_subsets[e].push_back(i);
            }
        }
    }

    // Group symmetry pre-seeding: if v == 2 * M (e.g. C(18,11,3) with M=9 -> Z_M 2-orbit), find best cyclic starter!
    vector<uint64_t> cyclic_seed_blocks(M, 0ULL);
    bool has_cyclic_seed = false;
    if (v == 2 * M && M <= 16) {
        Rng crng(seed ^ 0x517cc1b727220a95ULL);
        int kA = k / 2;
        int kB = k - kA;
        int best_cyc_u = num_subsets + 1;
        uint64_t maskM = (1ULL << M) - 1ULL;
        auto shift2 = [&](uint64_t blk) {
            uint64_t a = blk & maskM;
            uint64_t b = (blk >> M) & maskM;
            uint64_t a2 = ((a << 1) | (a >> (M - 1))) & maskM;
            uint64_t b2 = ((b << 1) | (b >> (M - 1))) & maskM;
            return a2 | (b2 << M);
        };
        for (int trial = 0; trial < 1500; ++trial) {
            uint64_t mA = 0, mB = 0;
            while (__builtin_popcountll(mA) < kA) mA |= (1ULL << crng.rand_int(M));
            while (__builtin_popcountll(mB) < kB) mB |= (1ULL << crng.rand_int(M));
            vector<uint64_t> blks(M);
            blks[0] = mA | (mB << M);
            for (int b = 1; b < M; ++b) blks[b] = shift2(blks[b - 1]);
            int u = 0;
            for (int i = 0; i < num_subsets; ++i) {
                uint64_t sub = t_subsets[i];
                bool ok = false;
                for (int b = 0; b < M; ++b) if ((blks[b] & sub) == sub) { ok = true; break; }
                if (!ok && ++u >= best_cyc_u) break;
            }
            if (u < best_cyc_u) {
                best_cyc_u = u;
                cyclic_seed_blocks = blks;
                has_cyclic_seed = true;
            }
        }
    }

    // Conflict-directed Tabu step evaluates ~60 candidate swaps per step, so convert SA-equivalent iters cleanly
    const unsigned int hw_threads = max(1u, min(4u, thread::hardware_concurrency()));
    mutex best_mtx;
    vector<uint64_t> best_global_blocks(M, 0ULL);
    int global_best_uncovered = num_subsets + 1;
    uint64_t total_evals = 0;

    auto worker = [&](unsigned int tid) {
        Rng rng(seed ^ (0x9e3779b97f4a7c15ULL * (tid + 1)));
        uint64_t thread_budget = max<uint64_t>(20000, max_iters / hw_threads);
        uint64_t local_evals = 0;

        int deg_hi = (M * k + v - 1) / v;
        int deg_lo = (M * k) / v;
        int num_hi = (M * k) - deg_lo * v;

        int restart = 0;
        while (local_evals < thread_budget) {
            {
                lock_guard<mutex> lk(best_mtx);
                if (global_best_uncovered == 0) break;
            }
            vector<uint64_t> blocks(M, 0ULL);
            if (restart == 0 && tid == 0 && has_cyclic_seed) {
                blocks = cyclic_seed_blocks;
            } else {
                // Balanced Schonheim column-degree initialization
                bool built = false;
                for (int att = 0; att < 30 && !built; ++att) {
                    fill(blocks.begin(), blocks.end(), 0ULL);
                    vector<int> rem_cap(M, k);
                    vector<int> ord(v);
                    iota(ord.begin(), ord.end(), 0);
                    for (int i = 0; i < v; ++i) swap(ord[i], ord[i + rng.rand_int(v - i)]);
                    bool ok = true;
                    for (int idx = 0; idx < v; ++idx) {
                        int e = ord[idx];
                        int d = (idx < num_hi) ? deg_hi : deg_lo;
                        vector<int> bo(M);
                        iota(bo.begin(), bo.end(), 0);
                        for (int i = 0; i < M; ++i) swap(bo[i], bo[i + rng.rand_int(M - i)]);
                        stable_sort(bo.begin(), bo.end(), [&](int a, int b) { return rem_cap[a] > rem_cap[b]; });
                        if (d > M || rem_cap[bo[d - 1]] <= 0) { ok = false; break; }
                        for (int j = 0; j < d; ++j) {
                            blocks[bo[j]] |= (1ULL << e);
                            rem_cap[bo[j]]--;
                        }
                    }
                    if (ok) built = true;
                }
                if (!built) {
                    vector<int> perm(v);
                    iota(perm.begin(), perm.end(), 0);
                    for (int b = 0; b < M; ++b) {
                        for (int i = 0; i < v; ++i) swap(perm[i], perm[i + rng.rand_int(v - i)]);
                        for (int i = 0; i < k; ++i) blocks[b] |= (1ULL << perm[i]);
                    }
                }
            }
            ++restart;

            vector<int> cov(num_subsets, 0), uncov_list, uncov_pos(num_subsets, -1);
            auto rebuild = [&]() {
                uncov_list.clear();
                fill(uncov_pos.begin(), uncov_pos.end(), -1);
                for (int i = 0; i < num_subsets; ++i) {
                    uint64_t sub = t_subsets[i];
                    int c = 0;
                    for (int b = 0; b < M; ++b) if ((blocks[b] & sub) == sub) ++c;
                    cov[i] = c;
                    if (c == 0) {
                        uncov_pos[i] = static_cast<int>(uncov_list.size());
                        uncov_list.push_back(i);
                    }
                }
            };
            rebuild();

            auto apply_1swap = [&](int b, int e_rem, int e_add) {
                uint64_t old_blk = blocks[b];
                uint64_t new_blk = (old_blk ^ (1ULL << e_rem)) | (1ULL << e_add);
                blocks[b] = new_blk;
                for (int s : elem_to_subsets[e_rem]) {
                    uint64_t sub = t_subsets[s];
                    if ((old_blk & sub) == sub && !((sub >> e_add) & 1ULL)) {
                        if (--cov[s] == 0) {
                            uncov_pos[s] = static_cast<int>(uncov_list.size());
                            uncov_list.push_back(s);
                        }
                    }
                }
                for (int s : elem_to_subsets[e_add]) {
                    uint64_t sub = t_subsets[s];
                    if ((new_blk & sub) == sub && !((sub >> e_rem) & 1ULL)) {
                        if (++cov[s] == 1) {
                            int pos = uncov_pos[s], last = uncov_list.back();
                            uncov_list[pos] = last;
                            uncov_pos[last] = pos;
                            uncov_list.pop_back();
                            uncov_pos[s] = -1;
                        }
                    }
                }
            };

            vector<vector<uint64_t>> tabu(M, vector<uint64_t>(v, 0));
            int local_best = static_cast<int>(uncov_list.size());
            uint64_t last_imp = 0;
            const uint64_t max_tabu_steps = 55000;

            for (uint64_t step = 1; step <= max_tabu_steps && local_evals < thread_budget; ++step) {
                int cur_u = static_cast<int>(uncov_list.size());
                if (cur_u < local_best) {
                    local_best = cur_u;
                    last_imp = step;
                }
                if (cur_u < global_best_uncovered) {
                    lock_guard<mutex> lk(best_mtx);
                    if (cur_u < global_best_uncovered) {
                        global_best_uncovered = cur_u;
                        best_global_blocks = blocks;
                    }
                    if (global_best_uncovered == 0) break;
                }
                if (cur_u == 0) break;

                // Exact 4-column SOS-DP LNS repair when near frontier (t == 3, M <= 12)
                if (t == 3 && M <= 12 && v >= 8 && cur_u <= 5 && (step % 450 == 0)) {
                    uint64_t u_elems = 0;
                    for (int sid : uncov_list) u_elems |= t_subsets[sid];
                    vector<int> pu, po;
                    for (int e = 0; e < v; ++e) (((u_elems >> e) & 1ULL) ? pu : po).push_back(e);
                    for (int tr = 0; tr < 6; ++tr) {
                        for (int i = 0; i < (int)pu.size(); ++i) swap(pu[i], pu[i + rng.rand_int((uint32_t)pu.size() - i)]);
                        for (int i = 0; i < (int)po.size(); ++i) swap(po[i], po[i + rng.rand_int((uint32_t)po.size() - i)]);
                        array<int, 4> cols;
                        int tu = min<int>(3, (int)pu.size());
                        for (int i = 0; i < tu; ++i) cols[i] = pu[i];
                        for (int i = tu; i < 4; ++i) cols[i] = po[i - tu];
                        auto cb = blocks;
                        int nu = exact_4col_sos_repair(v, M, cb, cols);
                        local_evals += 250;
                        if (nu < cur_u) {
                            blocks = cb;
                            rebuild();
                            break;
                        }
                    }
                    continue;
                }

                // Conflict-directed move selection: pick an uncovered t-subset
                int tid_sub = uncov_list[rng.rand_int(cur_u)];
                uint64_t tmask = t_subsets[tid_sub];

                int best_du = 999999, best_dcrit = 999999;
                int best_b = -1, best_rem = -1, best_add = -1, ties = 0;

                for (int pass = 0; pass < 2 && best_b == -1; ++pass) {
                    int req_miss = (pass == 0) ? 1 : 2;
                    for (int b = 0; b < M; ++b) {
                        uint64_t blk = blocks[b];
                        uint64_t miss = tmask & ~blk;
                        if (__builtin_popcountll(miss) != req_miss) continue;
                        uint64_t m_it = miss;
                        while (m_it) {
                            int e_add = __builtin_ctzll(m_it);
                            m_it &= m_it - 1;
                            uint64_t cand_rem = blk & ~tmask;
                            while (cand_rem) {
                                int e_rem = __builtin_ctzll(cand_rem);
                                cand_rem &= cand_rem - 1;
                                ++local_evals;
                                uint64_t new_blk = (blk ^ (1ULL << e_rem)) | (1ULL << e_add);
                                int du = 0, dcrit = 0;
                                for (int s : elem_to_subsets[e_rem]) {
                                    uint64_t sub = t_subsets[s];
                                    if ((blk & sub) == sub && !((sub >> e_add) & 1ULL)) {
                                        if (cov[s] == 1) { ++du; --dcrit; }
                                        else if (cov[s] == 2) ++dcrit;
                                    }
                                }
                                for (int s : elem_to_subsets[e_add]) {
                                    uint64_t sub = t_subsets[s];
                                    if ((new_blk & sub) == sub && !((sub >> e_rem) & 1ULL)) {
                                        if (cov[s] == 0) { --du; ++dcrit; }
                                        else if (cov[s] == 1) --dcrit;
                                    }
                                }
                                bool is_tabu = (step < tabu[b][e_add] || step < tabu[b][e_rem]);
                                if (is_tabu && (cur_u + du >= local_best) && (cur_u + du >= global_best_uncovered)) continue;
                                if (du < best_du || (du == best_du && dcrit < best_dcrit)) {
                                    best_du = du; best_dcrit = dcrit;
                                    best_b = b; best_rem = e_rem; best_add = e_add; ties = 1;
                                } else if (du == best_du && dcrit == best_dcrit && rng.rand_int(++ties) == 0) {
                                    best_b = b; best_rem = e_rem; best_add = e_add;
                                }
                            }
                        }
                    }
                }

                // Ryser 2x2 degree-preserving switch when single swap cannot avoid energy barrier
                if (cur_u <= 5 && best_du > 0) {
                    int best_r_du = best_du;
                    int rb1 = -1, rb2 = -1, rx = -1, ry = -1, rties = 0;
                    for (int b2 = 0; b2 < M; ++b2) {
                        uint64_t blk2 = blocks[b2];
                        uint64_t miss = tmask & ~blk2;
                        if (__builtin_popcountll(miss) != 1) continue;
                        int x = __builtin_ctzll(miss);
                        uint64_t cand_y = blk2 & ~tmask;
                        while (cand_y) {
                            int y = __builtin_ctzll(cand_y);
                            cand_y &= cand_y - 1;
                            for (int b1 = 0; b1 < M; ++b1) {
                                if (b1 == b2) continue;
                                uint64_t blk1 = blocks[b1];
                                if (!((blk1 >> x) & 1ULL) || ((blk1 >> y) & 1ULL)) continue;
                                if (step < tabu[b2][x] && step < tabu[b1][y]) continue;
                                ++local_evals;
                                uint64_t nb1 = (blk1 ^ (1ULL << x)) | (1ULL << y);
                                uint64_t nb2 = (blk2 ^ (1ULL << y)) | (1ULL << x);
                                int du = 0;
                                for (int s : elem_to_subsets[x]) {
                                    uint64_t sub = t_subsets[s];
                                    if ((sub >> y) & 1ULL) continue;
                                    int dc = (((nb2 & sub) == sub) ? 1 : 0) - (((blk1 & sub) == sub) ? 1 : 0);
                                    if (dc == -1 && cov[s] == 1) ++du;
                                    else if (dc == 1 && cov[s] == 0) --du;
                                }
                                for (int s : elem_to_subsets[y]) {
                                    uint64_t sub = t_subsets[s];
                                    if ((sub >> x) & 1ULL) continue;
                                    int dc = (((nb1 & sub) == sub) ? 1 : 0) - (((blk2 & sub) == sub) ? 1 : 0);
                                    if (dc == -1 && cov[s] == 1) ++du;
                                    else if (dc == 1 && cov[s] == 0) --du;
                                }
                                if (du < best_r_du) {
                                    best_r_du = du; rb1 = b1; rb2 = b2; rx = x; ry = y; rties = 1;
                                } else if (du == best_r_du && rb1 != -1 && rng.rand_int(++rties) == 0) {
                                    rb1 = b1; rb2 = b2; rx = x; ry = y;
                                }
                            }
                        }
                    }
                    if (rb1 != -1) {
                        apply_1swap(rb1, rx, ry);
                        apply_1swap(rb2, ry, rx);
                        uint64_t ten = 8 + rng.rand_int(10);
                        tabu[rb1][rx] = step + ten;
                        tabu[rb2][ry] = step + ten;
                        continue;
                    }
                }

                if (best_b == -1) {
                    best_b = rng.rand_int(M);
                    uint64_t blk = blocks[best_b];
                    int r1 = rng.rand_int(k), r2 = rng.rand_int(v - k);
                    for (int e = 0; e < v; ++e) {
                        if ((blk >> e) & 1ULL) { if (r1-- == 0) best_rem = e; }
                        else { if (r2-- == 0) best_add = e; }
                    }
                }
                apply_1swap(best_b, best_rem, best_add);
                uint64_t ten = 8 + rng.rand_int(10);
                tabu[best_b][best_rem] = step + ten;
                tabu[best_b][best_add] = step + (ten / 2);

                if (step - last_imp > 8000) {
                    last_imp = step;
                    for (int kick = 0; kick < 2; ++kick) {
                        int b1 = rng.rand_int(M), b2 = rng.rand_int(M - 1);
                        if (b2 >= b1) ++b2;
                        uint64_t d1 = blocks[b1] & ~blocks[b2];
                        uint64_t d2 = blocks[b2] & ~blocks[b1];
                        if (d1 && d2) {
                            int x = -1, y = -1;
                            int r1 = rng.rand_int(__builtin_popcountll(d1));
                            int r2 = rng.rand_int(__builtin_popcountll(d2));
                            for (int e = 0; e < v; ++e) {
                                if ((d1 >> e) & 1ULL) { if (r1-- == 0) x = e; }
                                if ((d2 >> e) & 1ULL) { if (r2-- == 0) y = e; }
                            }
                            apply_1swap(b1, x, y);
                            apply_1swap(b2, y, x);
                        }
                    }
                }
            }
        }
        lock_guard<mutex> lk(best_mtx);
        total_evals += local_evals;
    };

    vector<thread> pool;
    for (unsigned int tid = 0; tid < hw_threads; ++tid) pool.emplace_back(worker, tid);
    for (auto& th : pool) th.join();

    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();

    cout << fixed << setprecision(4);
    cout << "{\"ok\":true,\"kind\":\"covering_design\",\"v\":" << v << ",\"k\":" << k
         << ",\"t\":" << t << ",\"target_blocks\":" << M
         << ",\"total_t_subsets\":" << num_subsets
         << ",\"best_uncovered_subsets\":" << global_best_uncovered
         << ",\"solved\":" << (global_best_uncovered == 0 ? "true" : "false")
         << ",\"iterations\":" << total_evals
         << ",\"elapsed_seconds\":" << elapsed
         << ",\"best_blocks\":[";
    for (int b = 0; b < M; ++b) {
        if (b > 0) cout << ",";
        cout << "[";
        bool first = true;
        for (int e = 0; e < v; ++e) {
            if ((best_global_blocks[b] >> e) & 1ULL) {
                if (!first) cout << ",";
                cout << (e + 1);
                first = false;
            }
        }
        cout << "]";
    }
    cout << "]}\n";
    return 0;
}

// ============================================================================
// 2. Constant Weight Code A(n, d, w) search for M codewords (best_known + 1)
//    Upgraded with Conflict-Directed Tabu Search & Multi-threading!
// ============================================================================
int run_constant_weight_code(int n, int d, int w, int M, uint64_t max_iters, uint64_t seed) {
    if (n > 64) {
        cout << "{\"ok\":false,\"error\":\"n > 64 not supported\"}\n";
        return 1;
    }
    int max_dot = w - (d + 1) / 2;
    auto t0 = chrono::steady_clock::now();

    const unsigned int hw_threads = max(1u, min(4u, thread::hardware_concurrency()));
    mutex best_mtx;
    vector<uint64_t> global_best_words(M, 0ULL);
    int global_best_violation = 1e9;
    int global_best_bad_pairs = 1e9;
    uint64_t total_evals = 0;

    auto pair_pen = [&](uint64_t a, uint64_t b) -> int {
        int ov = __builtin_popcountll(a & b);
        return ov > max_dot ? (ov - max_dot) : 0;
    };

    auto worker = [&](unsigned int tid) {
        Rng rng(seed ^ (0x94d049bb133111ebULL * (tid + 1)));
        uint64_t thread_budget = max<uint64_t>(25000, max_iters / hw_threads);
        uint64_t local_evals = 0;

        while (local_evals < thread_budget) {
            {
                lock_guard<mutex> lk(best_mtx);
                if (global_best_violation == 0) break;
            }
            vector<uint64_t> words(M, 0ULL);
            vector<int> perm(n);
            iota(perm.begin(), perm.end(), 0);
            for (int i = 0; i < M; ++i) {
                for (int p = 0; p < n; ++p) swap(perm[p], perm[p + rng.rand_int(n - p)]);
                for (int p = 0; p < w; ++p) words[i] |= (1ULL << perm[p]);
            }

            int energy = 0, bad_pairs = 0;
            vector<int> word_pen(M, 0);
            for (int i = 0; i < M; ++i) {
                for (int j = i + 1; j < M; ++j) {
                    int p = pair_pen(words[i], words[j]);
                    if (p > 0) {
                        energy += p;
                        ++bad_pairs;
                        word_pen[i] += p;
                        word_pen[j] += p;
                    }
                }
            }

            vector<vector<uint64_t>> tabu(M, vector<uint64_t>(n, 0));
            int local_best = energy;
            uint64_t last_imp = 0;

            for (uint64_t step = 1; step <= 25000 && local_evals < thread_budget; ++step) {
                if (energy < local_best) { local_best = energy; last_imp = step; }
                if (energy < global_best_violation || (energy == global_best_violation && bad_pairs < global_best_bad_pairs)) {
                    lock_guard<mutex> lk(best_mtx);
                    if (energy < global_best_violation || (energy == global_best_violation && bad_pairs < global_best_bad_pairs)) {
                        global_best_violation = energy;
                        global_best_bad_pairs = bad_pairs;
                        global_best_words = words;
                    }
                    if (global_best_violation == 0) break;
                }
                if (energy == 0) break;

                vector<int> bad_words;
                for (int i = 0; i < M; ++i) if (word_pen[i] > 0) bad_words.push_back(i);
                int i = bad_words[rng.rand_int((uint32_t)bad_words.size())];
                uint64_t old_w = words[i];

                int best_delta = 999999, best_dbad = 999999;
                int best_off = -1, best_on = -1, ties = 0;

                // Evaluate full 1-swap neighborhood of violating codeword i (w * (n - w) swaps)
                uint64_t ones_m = old_w;
                uint64_t zeros_m = (((n == 64) ? ~0ULL : ((1ULL << n) - 1ULL)) ^ old_w);
                uint64_t om = ones_m;
                while (om) {
                    int b_off = __builtin_ctzll(om); om &= om - 1;
                    uint64_t zm = zeros_m;
                    while (zm) {
                        int b_on = __builtin_ctzll(zm); zm &= zm - 1;
                        ++local_evals;
                        uint64_t new_w = (old_w ^ (1ULL << b_off)) | (1ULL << b_on);
                        int new_psum = 0, dbad = 0;
                        for (int j = 0; j < M; ++j) {
                            if (j == i) continue;
                            int po = pair_pen(old_w, words[j]);
                            int pn = pair_pen(new_w, words[j]);
                            new_psum += pn;
                            if (po > 0 && pn == 0) --dbad;
                            else if (po == 0 && pn > 0) ++dbad;
                        }
                        int delta = new_psum - word_pen[i];
                        bool is_tabu = (step < tabu[i][b_on] || step < tabu[i][b_off]);
                        if (is_tabu && (energy + delta >= local_best) && (energy + delta >= global_best_violation)) continue;
                        if (delta < best_delta || (delta == best_delta && dbad < best_dbad)) {
                            best_delta = delta; best_dbad = dbad; best_off = b_off; best_on = b_on; ties = 1;
                        } else if (delta == best_delta && dbad == best_dbad && rng.rand_int(++ties) == 0) {
                            best_off = b_off; best_on = b_on;
                        }
                    }
                }

                if (best_off == -1) {
                    int r1 = rng.rand_int(w), r0 = rng.rand_int(n - w);
                    for (int b = 0; b < n; ++b) {
                        if ((old_w >> b) & 1ULL) { if (r1-- == 0) best_off = b; }
                        else { if (r0-- == 0) best_on = b; }
                    }
                }
                uint64_t new_w = (old_w ^ (1ULL << best_off)) | (1ULL << best_on);
                int new_psum = 0, dbad = 0;
                for (int j = 0; j < M; ++j) {
                    if (j == i) continue;
                    int po = pair_pen(old_w, words[j]);
                    int pn = pair_pen(new_w, words[j]);
                    word_pen[j] += (pn - po);
                    new_psum += pn;
                    if (po > 0 && pn == 0) --dbad;
                    else if (po == 0 && pn > 0) ++dbad;
                }
                energy += (new_psum - word_pen[i]);
                bad_pairs += dbad;
                word_pen[i] = new_psum;
                words[i] = new_w;
                uint64_t ten = 7 + rng.rand_int(10);
                tabu[i][best_off] = step + ten;
                tabu[i][best_on] = step + (ten / 2);

                if (step - last_imp > 1200) {
                    last_imp = step;
                    // Perturb one bad word randomly
                    int kw = bad_words[rng.rand_int((uint32_t)bad_words.size())];
                    for (int s = 0; s < 2; ++s) {
                        uint64_t ow = words[kw];
                        int ko = -1, kn = -1, r1 = rng.rand_int(w), r0 = rng.rand_int(n - w);
                        for (int b = 0; b < n; ++b) {
                            if ((ow >> b) & 1ULL) { if (r1-- == 0) ko = b; }
                            else { if (r0-- == 0) kn = b; }
                        }
                        uint64_t nw = (ow ^ (1ULL << ko)) | (1ULL << kn);
                        int nps = 0, db = 0;
                        for (int j = 0; j < M; ++j) {
                            if (j == kw) continue;
                            int po = pair_pen(ow, words[j]), pn = pair_pen(nw, words[j]);
                            word_pen[j] += (pn - po); nps += pn;
                            if (po > 0 && pn == 0) --db; else if (po == 0 && pn > 0) ++db;
                        }
                        energy += (nps - word_pen[kw]); bad_pairs += db;
                        word_pen[kw] = nps; words[kw] = nw;
                    }
                }
            }
        }
        lock_guard<mutex> lk(best_mtx);
        total_evals += local_evals;
    };

    vector<thread> pool;
    for (unsigned int tid = 0; tid < hw_threads; ++tid) pool.emplace_back(worker, tid);
    for (auto& th : pool) th.join();

    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();

    cout << fixed << setprecision(4);
    cout << "{\"ok\":true,\"kind\":\"constant_weight_code\",\"n\":" << n << ",\"d\":" << d
         << ",\"w\":" << w << ",\"target_codewords\":" << M << ",\"max_overlap\":" << max_dot
         << ",\"best_violation_energy\":" << global_best_violation
         << ",\"best_conflicting_pairs\":" << global_best_bad_pairs
         << ",\"solved\":" << (global_best_violation == 0 ? "true" : "false")
         << ",\"iterations\":" << total_evals
         << ",\"elapsed_seconds\":" << elapsed
         << ",\"best_codewords\":[";
    for (int i = 0; i < M; ++i) {
        if (i > 0) cout << ",";
        cout << "\"";
        for (int b = 0; b < n; ++b) {
            cout << (((global_best_words[i] >> b) & 1ULL) ? '1' : '0');
        }
        cout << "\"";
    }
    cout << "]}\n";
    return 0;
}

// ============================================================================
// 3. Ramsey R(s, t) coloring search on K_n (avoid red K_s and blue K_t)
//    Upgraded with:
//    - Multi-Orbit Block-Circulant Group Symmetry Reduction (Z_{n/r} r-orbit Cayley graphs)
//    - Warm-start checkpoint loading from saved witness (if present & matching n, s, t)
//    - Unrolled, pruned, upper-bound-capped Bron-Kerbosch bitmask clique counter
//    - Unbiased Conflict-Directed Clique-Tabu Search + Density-Preserving ILS Perturbations
//    - Multi-threaded search across available CPU cores
// ============================================================================
void count_cliques_rec(const uint64_t* adj, uint64_t cand, int rem, uint64_t& acc, uint64_t cap) {
    if (acc >= cap) return;
    if (rem == 0) { ++acc; return; }
    int pc = __builtin_popcountll(cand);
    if (pc < rem) return;
    if (rem == 1) { acc += pc; return; }
    if (rem == 2) {
        uint64_t m = cand;
        while (m) {
            int u = __builtin_ctzll(m); m &= m - 1;
            acc += __builtin_popcountll(adj[u] & m);
            if (acc >= cap) return;
        }
        return;
    }
    if (rem == 3) {
        uint64_t m = cand;
        while (m) {
            if (__builtin_popcountll(m) < 3) break;
            int u = __builtin_ctzll(m); m &= m - 1;
            uint64_t m2 = adj[u] & m;
            if (__builtin_popcountll(m2) < 2) continue;
            while (m2) {
                int v = __builtin_ctzll(m2); m2 &= m2 - 1;
                acc += __builtin_popcountll(adj[v] & m2);
                if (acc >= cap) return;
            }
        }
        return;
    }
    uint64_t m = cand;
    while (m) {
        if (acc >= cap || __builtin_popcountll(m) < rem) break;
        int u = __builtin_ctzll(m); m &= m - 1;
        uint64_t next_cand = adj[u] & m;
        if (__builtin_popcountll(next_cand) >= rem - 1) {
            count_cliques_rec(adj, next_cand, rem - 1, acc, cap);
        }
    }
}

inline uint64_t count_cliques_capped(const uint64_t* adj, uint64_t cand, int rem, uint64_t cap = UINT64_MAX) {
    uint64_t acc = 0;
    count_cliques_rec(adj, cand, rem, acc, cap);
    return acc;
}

bool find_one_clique(const uint64_t* adj, const int* order, int n, int pos, uint64_t cand, int rem, uint64_t cur, uint64_t& out) {
    if (rem == 0) { out = cur; return true; }
    if (__builtin_popcountll(cand) < rem) return false;
    for (int i = pos; i < n; ++i) {
        int u = order[i];
        if (!((cand >> u) & 1ULL)) continue;
        cand ^= (1ULL << u);
        if (find_one_clique(adj, order, n, i + 1, cand & adj[u], rem - 1, cur | (1ULL << u), out)) return true;
        if (__builtin_popcountll(cand) < rem) break;
    }
    return false;
}

// Generic r-orbit Z_m block-circulant group-symmetry search on n = r * m vertices!
void search_block_circulant(int n, int s, int t, int r_orbits, Rng& rng,
                            uint64_t& best_total, vector<uint64_t>& best_red_out, uint64_t& evals_acc) {
    int m = n / r_orbits;
    if (r_orbits * m != n || m < 4) return;
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    int intra_per_orb = m / 2;
    int num_intra = r_orbits * intra_per_orb;
    vector<pair<int, int>> opairs;
    for (int i = 0; i < r_orbits; ++i)
        for (int j = i + 1; j < r_orbits; ++j) opairs.push_back({i, j});
    int num_inter = static_cast<int>(opairs.size()) * m;
    int total_bits = num_intra + num_inter;

    // Target critical red degree range
    int target_deg = (s == 3) ? max(4, min(t - 1, static_cast<int>(round(0.22 * (n - 1)))))
                              : max(4, static_cast<int>(round((double)s / (s + t) * (n - 1))));
    int deg_lo = max(3, target_deg - 1);
    int deg_hi = min(n - 2, target_deg + 1);

    auto get_orb_deg = [&](const vector<uint8_t>& bits, int orb) {
        int dg = 0;
        for (int d = 1; d <= intra_per_orb; ++d) {
            if (bits[orb * intra_per_orb + (d - 1)]) {
                dg += (m % 2 == 0 && d == intra_per_orb) ? 1 : 2;
            }
        }
        for (size_t p = 0; p < opairs.size(); ++p) {
            if (opairs[p].first == orb || opairs[p].second == orb) {
                for (int d = 0; d < m; ++d) dg += bits[num_intra + p * m + d];
            }
        }
        return dg;
    };

    auto build_graph = [&](const vector<uint8_t>& bits, uint64_t* red, uint64_t* blue) {
        for (int i = 0; i < n; ++i) red[i] = 0;
        for (int orb = 0; orb < r_orbits; ++orb) {
            int base = orb * m;
            for (int d = 1; d <= intra_per_orb; ++d) {
                if (bits[orb * intra_per_orb + (d - 1)]) {
                    for (int x = 0; x < m; ++x) {
                        int y = (x + d) % m;
                        red[base + x] |= (1ULL << (base + y));
                        red[base + y] |= (1ULL << (base + x));
                    }
                }
            }
        }
        for (size_t p = 0; p < opairs.size(); ++p) {
            int bA = opairs[p].first * m, bB = opairs[p].second * m;
            for (int d = 0; d < m; ++d) {
                if (bits[num_intra + p * m + d]) {
                    for (int x = 0; x < m; ++x) {
                        int y = (x + d) % m;
                        red[bA + x] |= (1ULL << (bB + y));
                        red[bB + y] |= (1ULL << (bA + x));
                    }
                }
            }
        }
        for (int i = 0; i < n; ++i) blue[i] = all_mask ^ (1ULL << i) ^ red[i];
    };

    vector<uint64_t> red(n, 0), blue(n, 0), nr(n, 0), nb(n, 0);
    for (int restart = 0; restart < 18; ++restart) {
        vector<uint8_t> bits(total_bits, 0);
        // Randomly populate bits until each orbit reaches target_deg
        for (int att = 0; att < 300; ++att) {
            bool all_ok = true;
            for (int orb = 0; orb < r_orbits; ++orb) if (get_orb_deg(bits, orb) < deg_lo) all_ok = false;
            if (all_ok) break;
            int bit = rng.rand_int(total_bits);
            if (!bits[bit]) {
                bits[bit] = 1;
                bool over = false;
                for (int orb = 0; orb < r_orbits; ++orb) if (get_orb_deg(bits, orb) > deg_hi) over = true;
                if (over) bits[bit] = 0;
            }
        }
        build_graph(bits, red.data(), blue.data());
        uint64_t rs = count_cliques_capped(red.data(), all_mask, s, 3000);
        uint64_t bt = count_cliques_capped(blue.data(), all_mask, t, 3000);
        evals_acc += 2;
        vector<uint64_t> tabu(total_bits, 0);
        uint64_t loc_best = rs + bt;

        for (uint64_t step = 1; step <= 220; ++step) {
            if (rs + bt < best_total) {
                best_total = rs + bt;
                best_red_out = red;
                if (best_total == 0) return;
            }
            if (rs + bt < loc_best) loc_best = rs + bt;

            int best_bit = -1;
            uint64_t best_val = UINT64_MAX;
            for (int tr = 0; tr < 24; ++tr) {
                int bit = rng.rand_int(total_bits);
                bits[bit] ^= 1;
                bool ok = true;
                for (int orb = 0; orb < r_orbits; ++orb) {
                    int dg = get_orb_deg(bits, orb);
                    if (dg < deg_lo || dg > deg_hi) { ok = false; break; }
                }
                if (ok) {
                    build_graph(bits, nr.data(), nb.data());
                    uint64_t crs = count_cliques_capped(nr.data(), all_mask, s, best_val);
                    ++evals_acc;
                    if (crs < best_val) {
                        uint64_t cbt = count_cliques_capped(nb.data(), all_mask, t, best_val - crs);
                        if (!(step < tabu[bit] && crs + cbt >= loc_best && crs + cbt >= best_total)) {
                            if (crs + cbt < best_val) { best_val = crs + cbt; best_bit = bit; }
                        }
                    }
                }
                bits[bit] ^= 1;
            }
            if (best_bit == -1) break;
            bits[best_bit] ^= 1;
            build_graph(bits, red.data(), blue.data());
            rs = count_cliques_capped(red.data(), all_mask, s, 3000);
            bt = count_cliques_capped(blue.data(), all_mask, t, 3000);
            tabu[best_bit] = step + 7 + rng.rand_int(9);
        }
    }
}

// Try loading any saved matching Ramsey witness from data/witnesses/*.json for warm-starting
bool try_load_saved_ramsey_witness(const string& bin_path, int n, int s, int t, vector<uint64_t>& out_red) {
    namespace fs = std::filesystem;
    fs::path wdir = fs::path(bin_path).parent_path() / "data" / "witnesses";
    if (!fs::exists(wdir)) return false;
    string target_file = "ramsey-r-" + to_string(s) + "-" + to_string(t) + ".json";
    fs::path fpath = wdir / target_file;
    if (!fs::exists(fpath)) return false;
    ifstream in(fpath);
    if (!in) return false;
    string content((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
    regex hex_re("\"0x([0-9a-fA-F]+)\"");
    vector<uint64_t> rows;
    for (sregex_iterator it(content.begin(), content.end(), hex_re), end; it != end; ++it) {
        rows.push_back(stoull((*it)[1].str(), nullptr, 16));
    }
    if (static_cast<int>(rows.size()) == n) {
        out_red = move(rows);
        return true;
    }
    return false;
}

int run_ramsey(const string& bin_path, int n, int s, int t, uint64_t max_iters, uint64_t seed) {
    if (n > 64) {
        cout << "{\"ok\":false,\"error\":\"n > 64 not supported\"}\n";
        return 1;
    }
    auto t0 = chrono::steady_clock::now();
    uint64_t all_mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);

    vector<uint64_t> saved_red;
    bool has_saved = try_load_saved_ramsey_witness(bin_path, n, s, t, saved_red);

    const unsigned int hw_threads = max(1u, min(4u, thread::hardware_concurrency()));
    mutex best_mtx;
    vector<uint64_t> global_best_red(n, 0ULL);
    uint64_t global_best_energy = UINT64_MAX;
    uint64_t global_best_red_k = 0, global_best_blue_k = 0;
    uint64_t total_evals = 0;

    if (has_saved) {
        vector<uint64_t> sb(n);
        for (int i = 0; i < n; ++i) sb[i] = all_mask ^ (1ULL << i) ^ saved_red[i];
        uint64_t sr = count_cliques_capped(saved_red.data(), all_mask, s);
        uint64_t sbl = count_cliques_capped(sb.data(), all_mask, t);
        global_best_energy = sr + sbl;
        global_best_red_k = sr;
        global_best_blue_k = sbl;
        global_best_red = saved_red;
    }

    auto worker = [&](unsigned int tid) {
        Rng rng(seed ^ (0xbf58476d1ce4e5b9ULL * (tid + 1)));
        uint64_t thread_budget = max<uint64_t>(15000, max_iters / hw_threads);
        uint64_t local_evals = 0;

        // 1. Multi-orbit Block-Circulant Group Symmetry Seeding!
        uint64_t group_best = UINT64_MAX;
        vector<uint64_t> group_red(n, 0ULL);
        for (int r_orb : {2, 4, 5, 8}) {
            if (n % r_orb == 0 && (n / r_orb) >= 5) {
                search_block_circulant(n, s, t, r_orb, rng, group_best, group_red, local_evals);
            }
        }
        if (group_best < global_best_energy) {
            vector<uint64_t> gb(n);
            for (int i = 0; i < n; ++i) gb[i] = all_mask ^ (1ULL << i) ^ group_red[i];
            uint64_t gr = count_cliques_capped(group_red.data(), all_mask, s);
            uint64_t gbl = count_cliques_capped(gb.data(), all_mask, t);
            lock_guard<mutex> lk(best_mtx);
            if (gr + gbl < global_best_energy) {
                global_best_energy = gr + gbl;
                global_best_red_k = gr;
                global_best_blue_k = gbl;
                global_best_red = group_red;
            }
        }

        // 2. Unbiased Conflict-Directed Clique-Tabu + Density-Preserving ILS!
        vector<uint64_t> red(n, 0ULL), blue(n, 0ULL);
        {
            lock_guard<mutex> lk(best_mtx);
            if (global_best_energy < UINT64_MAX && (tid == 0 || group_best == UINT64_MAX)) {
                red = global_best_red;
            } else if (group_best < UINT64_MAX) {
                red = group_red;
            } else {
                double p_red = (s == 3) ? 0.22 : (static_cast<double>(s) / (s + t));
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v)
                        if (rng.rand_double() < p_red) { red[u] |= (1ULL << v); red[v] |= (1ULL << u); }
            }
        }
        for (int i = 0; i < n; ++i) blue[i] = all_mask ^ (1ULL << i) ^ red[i];

        uint64_t red_cnt = count_cliques_capped(red.data(), all_mask, s, 200000);
        uint64_t blue_cnt = count_cliques_capped(blue.data(), all_mask, t, 200000);
        vector<vector<uint64_t>> tabu(n, vector<uint64_t>(n, 0));
        vector<int> order(n);
        iota(order.begin(), order.end(), 0);

        vector<uint64_t> thread_best_red = red;
        uint64_t thread_best = red_cnt + blue_cnt;
        uint64_t local_best = thread_best;
        uint64_t last_imp = 0;
        uint64_t step = 0;

        while (local_evals < thread_budget) {
            ++step;
            uint64_t cur_total = red_cnt + blue_cnt;
            if (cur_total < thread_best) {
                thread_best = cur_total;
                thread_best_red = red;
                if (cur_total < global_best_energy) {
                    // Exact un-capped verification before committing global record!
                    uint64_t vr = count_cliques_capped(red.data(), all_mask, s);
                    uint64_t vb = count_cliques_capped(blue.data(), all_mask, t);
                    red_cnt = vr; blue_cnt = vb; cur_total = vr + vb;
                    thread_best = cur_total;
                    lock_guard<mutex> lk(best_mtx);
                    if (cur_total < global_best_energy) {
                        global_best_energy = cur_total;
                        global_best_red_k = vr;
                        global_best_blue_k = vb;
                        global_best_red = red;
                    }
                    if (global_best_energy == 0) break;
                }
            }
            if (global_best_energy == 0) break;
            if (cur_total < local_best) { local_best = cur_total; last_imp = step; }

            vector<pair<int, int>> cands;
            if (red_cnt > 0) {
                if (s == 3) {
                    vector<array<int, 3>> tris;
                    for (int u = 0; u < n; ++u) {
                        uint64_t m = red[u] & (~((1ULL << (u + 1)) - 1ULL));
                        while (m) {
                            int v = __builtin_ctzll(m); m &= m - 1;
                            uint64_t wm = red[u] & red[v] & (~((1ULL << (v + 1)) - 1ULL));
                            while (wm) { int w = __builtin_ctzll(wm); wm &= wm - 1; tris.push_back({u, v, w}); }
                        }
                    }
                    if (tris.size() <= 16) {
                        // Evaluate ALL red triangle edges when close to 0!
                        for (auto& tr : tris) {
                            cands.push_back({tr[0], tr[1]});
                            cands.push_back({tr[0], tr[2]});
                            cands.push_back({tr[1], tr[2]});
                        }
                    } else {
                        for (int k = 0; k < 8; ++k) {
                            auto& tr = tris[rng.rand_int((uint32_t)tris.size())];
                            cands.push_back({tr[0], tr[1]});
                            cands.push_back({tr[0], tr[2]});
                            cands.push_back({tr[1], tr[2]});
                        }
                    }
                } else {
                    for (int i = 0; i < n; ++i) swap(order[i], order[i + rng.rand_int(n - i)]);
                    uint64_t rc = 0;
                    if (find_one_clique(red.data(), order.data(), n, 0, all_mask, s, 0ULL, rc)) {
                        vector<int> vs;
                        while (rc) { vs.push_back(__builtin_ctzll(rc)); rc &= rc - 1; }
                        for (size_t i = 0; i < vs.size(); ++i)
                            for (size_t j = i + 1; j < vs.size(); ++j) cands.push_back({vs[i], vs[j]});
                    }
                }
            }

            if (blue_cnt > 0) {
                int samples = (blue_cnt <= 3) ? 2 : 1;
                for (int sp = 0; sp < samples; ++sp) {
                    for (int i = 0; i < n; ++i) swap(order[i], order[i + rng.rand_int(n - i)]);
                    uint64_t bc = 0;
                    if (find_one_clique(blue.data(), order.data(), n, 0, all_mask, t, 0ULL, bc)) {
                        vector<int> vs;
                        while (bc) { vs.push_back(__builtin_ctzll(bc)); bc &= bc - 1; }
                        struct EC { int u, v; int64_t dr; };
                        vector<EC> ec;
                        for (size_t i = 0; i < vs.size(); ++i) {
                            for (size_t j = i + 1; j < vs.size(); ++j) {
                                int u = vs[i], v = vs[j];
                                int64_t dr = (s == 3) ? __builtin_popcountll(red[u] & red[v])
                                                      : (int64_t)count_cliques_capped(red.data(), red[u] & red[v], s - 2, 100);
                                ec.push_back({u, v, dr});
                            }
                        }
                        for (int i = 0; i < (int)ec.size(); ++i) swap(ec[i], ec[i + rng.rand_int((uint32_t)ec.size() - i)]);
                        sort(ec.begin(), ec.end(), [](const EC& a, const EC& b) { return a.dr < b.dr; });
                        int keep = min<int>(12, (int)ec.size());
                        for (int i = 0; i < keep; ++i) cands.push_back({ec[i].u, ec[i].v});
                    }
                }
            }

            for (auto& p : cands) if (p.first > p.second) swap(p.first, p.second);
            sort(cands.begin(), cands.end());
            cands.erase(unique(cands.begin(), cands.end()), cands.end());

            int bu = -1, bv = -1;
            int64_t bdelta = INT64_MAX, bdr = 0, bdb = 0;
            int ties = 0;

            for (auto [u, v] : cands) {
                ++local_evals;
                bool is_r = ((red[u] >> v) & 1ULL) != 0;
                int64_t dr = (s == 3) ? __builtin_popcountll(red[u] & red[v])
                                      : (int64_t)count_cliques_capped(red.data(), red[u] & red[v], s - 2, 2000);
                if (is_r) dr = -dr;
                uint64_t cap_b = (bdelta == INT64_MAX) ? 600ULL : static_cast<uint64_t>(max<int64_t>(40, bdelta - dr + 5));
                int64_t db = (int64_t)count_cliques_capped(blue.data(), blue[u] & blue[v], t - 2, is_r ? cap_b : 5000ULL);
                if (!is_r) db = -db;

                int64_t delta = dr + db;
                uint64_t nt = static_cast<uint64_t>(static_cast<int64_t>(cur_total) + delta);
                if (step < tabu[u][v] && nt >= local_best && nt >= global_best_energy) continue;

                if (delta < bdelta) {
                    bdelta = delta; bu = u; bv = v; bdr = dr; bdb = db; ties = 1;
                } else if (delta == bdelta && rng.rand_int(++ties) == 0) {
                    bu = u; bv = v; bdr = dr; bdb = db;
                }
            }

            if (bu == -1 && !cands.empty()) {
                auto [u, v] = cands[rng.rand_int((uint32_t)cands.size())];
                bool is_r = ((red[u] >> v) & 1ULL) != 0;
                bdr = (s == 3) ? __builtin_popcountll(red[u] & red[v])
                               : (int64_t)count_cliques_capped(red.data(), red[u] & red[v], s - 2, 50000);
                if (is_r) bdr = -bdr;
                bdb = (int64_t)count_cliques_capped(blue.data(), blue[u] & blue[v], t - 2, 50000);
                if (!is_r) bdb = -bdb;
                bu = u; bv = v;
            }

            if (bu != -1) {
                red[bu] ^= (1ULL << bv); red[bv] ^= (1ULL << bu);
                blue[bu] ^= (1ULL << bv); blue[bv] ^= (1ULL << bu);
                if (bdb >= 600 || bdb <= -5000) {
                    red_cnt = count_cliques_capped(red.data(), all_mask, s, 200000);
                    blue_cnt = count_cliques_capped(blue.data(), all_mask, t, 200000);
                } else {
                    red_cnt = static_cast<uint64_t>(static_cast<int64_t>(red_cnt) + bdr);
                    blue_cnt = static_cast<uint64_t>(static_cast<int64_t>(blue_cnt) + bdb);
                }
                tabu[bu][bv] = step + 10 + rng.rand_int(16);
            }

            // Density-preserving conflict-guided ILS perturbation on stagnation!
            if (step - last_imp > 550) {
                last_imp = step;
                {
                    lock_guard<mutex> lk(best_mtx);
                    if (global_best_energy < thread_best) {
                        thread_best = global_best_energy;
                        thread_best_red = global_best_red;
                    }
                }
                red = thread_best_red;
                for (int i = 0; i < n; ++i) blue[i] = all_mask ^ (1ULL << i) ^ red[i];

                // Perform 2 density-preserving swaps: remove 1 red edge (preferring conflict triangles),
                // and add 1 blue->red edge with minimal common red neighbors!
                int swaps = 1 + rng.rand_int(3);
                for (int sw = 0; sw < swaps; ++sw) {
                    // Pick a red edge to flip to blue
                    vector<pair<int, int>> red_edges;
                    if (s == 3) {
                        for (int u = 0; u < n; ++u) {
                            uint64_t m = red[u] & (~((1ULL << (u + 1)) - 1ULL));
                            while (m) {
                                int v = __builtin_ctzll(m); m &= m - 1;
                                if (red[u] & red[v]) red_edges.push_back({u, v});
                            }
                        }
                    }
                    int ru = -1, rv = -1;
                    if (!red_edges.empty() && rng.rand_int(4) != 0) {
                        auto p = red_edges[rng.rand_int((uint32_t)red_edges.size())];
                        ru = p.first; rv = p.second;
                    } else {
                        for (int tr = 0; tr < 50; ++tr) {
                            int u = rng.rand_int(n), v = rng.rand_int(n - 1);
                            if (v >= u) ++v;
                            if ((red[u] >> v) & 1ULL) { ru = u; rv = v; break; }
                        }
                    }
                    if (ru != -1) {
                        red[ru] ^= (1ULL << rv); red[rv] ^= (1ULL << ru);
                        blue[ru] ^= (1ULL << rv); blue[rv] ^= (1ULL << ru);
                    }
                    // Pick a low-dr blue edge to flip to red (preserving edge density!)
                    int best_bu = -1, best_bv = -1, min_dr = 999;
                    for (int tr = 0; tr < 16; ++tr) {
                        int u = rng.rand_int(n), v = rng.rand_int(n - 1);
                        if (v >= u) ++v;
                        if ((u == ru && v == rv) || (u == rv && v == ru)) continue;
                        if (!((red[u] >> v) & 1ULL)) {
                            int dr = __builtin_popcountll(red[u] & red[v]);
                            if (dr < min_dr) { min_dr = dr; best_bu = u; best_bv = v; }
                        }
                    }
                    if (best_bu != -1 && rng.rand_int(5) != 0) {
                        red[best_bu] ^= (1ULL << best_bv); red[best_bv] ^= (1ULL << best_bu);
                        blue[best_bu] ^= (1ULL << best_bv); blue[best_bv] ^= (1ULL << best_bu);
                    }
                }
                red_cnt = count_cliques_capped(red.data(), all_mask, s, 200000);
                blue_cnt = count_cliques_capped(blue.data(), all_mask, t, 200000);
                local_best = red_cnt + blue_cnt;
            }
        }
        lock_guard<mutex> lk(best_mtx);
        total_evals += local_evals;
    };

    vector<thread> pool;
    for (unsigned int tid = 0; tid < hw_threads; ++tid) pool.emplace_back(worker, tid);
    for (auto& th : pool) th.join();

    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();

    cout << fixed << setprecision(4);
    cout << "{\"ok\":true,\"kind\":\"ramsey\",\"n\":" << n << ",\"s\":" << s << ",\"t\":" << t
         << ",\"best_total_monochromatic_cliques\":" << global_best_energy
         << ",\"best_red_Ks\":" << global_best_red_k
         << ",\"best_blue_Kt\":" << global_best_blue_k
         << ",\"solved\":" << (global_best_energy == 0 ? "true" : "false")
         << ",\"iterations\":" << total_evals
         << ",\"elapsed_seconds\":" << elapsed
         << ",\"red_adjacency_hex\":[";
    for (int u = 0; u < n; ++u) {
        if (u > 0) cout << ",";
        cout << "\"0x" << hex << (global_best_red[u] & all_mask) << dec << "\"";
    }
    cout << "]}\n";
    return 0;
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    if (argc < 2) {
        cerr << "Usage: frontier_engine <covering|cwc|ramsey> ...\n";
        return 1;
    }
    string mode = argv[1];
    if (mode == "covering" && argc >= 8) {
        return run_covering_design(stoi(argv[2]), stoi(argv[3]), stoi(argv[4]),
                                   stoi(argv[5]), stoull(argv[6]), stoull(argv[7]));
    }
    if (mode == "cwc" && argc >= 8) {
        return run_constant_weight_code(stoi(argv[2]), stoi(argv[3]), stoi(argv[4]),
                                        stoi(argv[5]), stoull(argv[6]), stoull(argv[7]));
    }
    if (mode == "ramsey" && argc >= 7) {
        return run_ramsey(argv[0], stoi(argv[2]), stoi(argv[3]), stoi(argv[4]),
                          stoull(argv[5]), stoull(argv[6]));
    }
    cerr << "Invalid arguments\n";
    return 1;
}
