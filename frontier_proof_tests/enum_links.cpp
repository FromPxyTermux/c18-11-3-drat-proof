// Fast exact S_r-canonical enumerator of (n, m, s)-covering design links with r blocks.
// Represents each point by its complement mask S subset [0..r-1] (bits = blocks MISSING the point).
// Exact covering condition (since n >= s): no <= s distinct masks in the support have bitwise OR == (1<<r)-1.
// Pruning uses only provably sound necessary conditions:
//   (1) popcount(S) <= r - schonheim(n-1, m-1, s-1)
//   (2) for any t <= s-1 chosen masks, popcount(OR) <= r - schonheim(n-t, m-t, s-t)
//   (3) for any t == s chosen masks, popcount(OR) <= r - 1
// Note: completeness does NOT rely on trusting this program; Phi_list certifies it via DRAT!
//
// Usage: ./enum_links n m s r [out_file]

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <string>
#include <vector>

static int schonheim(int v, int k, int t) {
    if (t <= 0) return 1;
    int val = 1;
    for (int i = t - 1; i >= 0; --i) {
        int num = (v - i) * val;
        int den = k - i;
        val = (num + den - 1) / den;
    }
    return val;
}

struct Solver {
    int n, m, s, r, c;
    int full_mask;
    std::vector<int> max_union; // max_union[t] for t=1..s
    std::vector<int> masks;     // candidate complement masks
    std::vector<int> mask_pop;
    std::vector<std::vector<int>> perms; // all r! permutations (only used for canonicalization when r <= 8)
    std::vector<std::vector<int>> mask_perm; // mask_perm[p][mask]
    std::set<std::vector<int>> canon_solutions;

    // Backtracking state
    std::vector<int> active_masks;
    std::vector<int> active_counts;
    int rem_points = 0;
    std::array<int, 16> rem_col{};
    uint64_t nodes = 0;

    // Also maintain DP/set of reachable OR-masks of size 1..s-1?
    // Since s <= 5 and support is tiny, incremental union sets per size are super fast.
    struct UnionLayer {
        std::vector<std::vector<int>> ors; // ors[t] = distinct ORs of t distinct active masks (t = 1..s-1)
        std::array<std::vector<uint8_t>, 6> seen;
    };

    void init_perms() {
        std::vector<int> p(r);
        for (int i = 0; i < r; ++i) p[i] = i;
        do {
            perms.push_back(p);
        } while (std::next_permutation(p.begin(), p.end()));
        int M = 1 << r;
        mask_perm.assign(perms.size(), std::vector<int>(M, 0));
        for (size_t pi = 0; pi < perms.size(); ++pi) {
            for (int mk = 0; mk < M; ++mk) {
                int nm = 0;
                for (int j = 0; j < r; ++j) {
                    if (mk & (1 << j)) nm |= (1 << perms[pi][j]);
                }
                mask_perm[pi][mk] = nm;
            }
        }
    }

    // Canonicalize multiset of (mask, count) under S_r:
    // Produce sorted vector of (mask) repeated count times? Actually represent as vector<int> of length n sorted,
    // wait: for fixed mask ordering, lexicographically smallest count vector over ALL masks 0..(1<<r)-1.
    // Even simpler & faster: map each (mask, count) to (permuted_mask, count), sort, pick lex-min vector of pairs (m, cnt).
    std::vector<int> canonical_key() const {
        std::vector<int> best;
        std::vector<std::pair<int, int>> tmp;
        tmp.reserve(active_masks.size());
        std::vector<int> cur;
        cur.reserve(active_masks.size() * 2);
        for (size_t pi = 0; pi < perms.size(); ++pi) {
            tmp.clear();
            const auto& mp = mask_perm[pi];
            for (size_t i = 0; i < active_masks.size(); ++i) {
                tmp.emplace_back(mp[active_masks[i]], active_counts[i]);
            }
            std::sort(tmp.begin(), tmp.end());
            cur.clear();
            for (auto& kv : tmp) {
                cur.push_back(kv.first);
                cur.push_back(kv.second);
            }
            if (best.empty() || cur < best) best = cur;
        }
        return best;
    }

    // Simple symmetry-breaking check for pure backtracking: we enforce using masks in order,
    // and column-degree order isn't broken globally — instead we solve the exact multiset equation
    // over masks using MRV / column-first branching!
    // Wait: column-first branching (or mask-index branching with tight bounds) works when we fix
    // masks in decreasing popcount order? Actually let's measure with standard branch + column sum bounds.
    // Crucial bound: with remaining points P and remaining column deficits rem_col[0..r-1]:
    //   sum(rem_col) must be in [0, P * max_w] (and min_pop of remaining masks * P <= sum(rem_col))
    //   each rem_col[j] <= P (since each point can add at most 1 to col j).
    // Even stronger: pick the column j with the LARGEST rem_col[j] > 0; wait, or pick the mask with largest weight
    // and branch on its count!
    // Let's also support "must cover all remaining col deficits using remaining masks[idx..]".

    std::vector<int> suffix_max_col_mask;

    void dfs_counts(int idx, UnionLayer& ul, int rem_sum_col) {
        ++nodes;
        if (rem_points == 0) {
            if (rem_sum_col == 0) {
                auto key = canonical_key();
                canon_solutions.insert(std::move(key));
            }
            return;
        }
        // Check column bounds
        int max_rem_col = 0;
        int need_bits = 0;
        for (int j = 0; j < r; ++j) {
            if (rem_col[j] > rem_points) return;
            if (rem_col[j] > max_rem_col) max_rem_col = rem_col[j];
            if (rem_col[j] > 0) need_bits |= (1 << j);
        }
        if (rem_sum_col > rem_points * max_union[1]) return;
        if (idx >= (int)masks.size()) return;
        if ((need_bits & suffix_max_col_mask[idx]) != need_bits) return;

        // Remaining masks are sorted in DECREASING popcount order, so max possible popcount left is mask_pop[idx]
        if (rem_sum_col > rem_points * mask_pop[idx]) return;

        int mk = masks[idx];
        int mp = mask_pop[idx];

        // Compute upper bound on how many copies of mk we can take
        int ub = rem_points;
        for (int j = 0; j < r; ++j) {
            if (mk & (1 << j)) ub = std::min(ub, rem_col[j]);
        }

        // Check if taking mk >= 1 is compatible with existing union layers
        bool ok_compat = (mp <= max_union[1]);
        if (ok_compat) {
            for (int t = 1; t <= s - 1 && ok_compat; ++t) {
                int lim = (t + 1 <= s - 1) ? max_union[t + 1] : (r - 1);
                for (int prev : ul.ors[t]) {
                    if (__builtin_popcount(prev | mk) > lim) {
                        ok_compat = false;
                        break;
                    }
                }
            }
        }
        // Wait: if we have a single mask, can taking count > 1 violate anything?
        // No, union of identical masks equals the mask itself.

        // Check if column j is ONLY covered by mk among remaining masks -> forces count >= rem_col[j]
        int lb = 0;
        if (idx + 1 < (int)masks.size()) {
            int rest_bits = suffix_max_col_mask[idx + 1];
            int only_here = need_bits & ~rest_bits;
            for (int j = 0; j < r; ++j) {
                if (only_here & (1 << j)) lb = std::max(lb, rem_col[j]);
            }
            // Also remaining sum_col <= (rem_points - cnt) * mask_pop[idx+1] + cnt * mp
            // => cnt * (mp - p_next) >= rem_sum_col - rem_points * p_next
            int p_next = mask_pop[idx + 1];
            if (mp > p_next) {
                int rhs = rem_sum_col - rem_points * p_next;
                if (rhs > 0) {
                    int need_cnt = (rhs + (mp - p_next) - 1) / (mp - p_next);
                    lb = std::max(lb, need_cnt);
                }
            } else if (mp == p_next) {
                // no extra lower bound from popcount
            }
        } else {
            // last mask
            if (mp == 0) {
                if (rem_sum_col != 0) return;
                lb = ub = rem_points;
            } else {
                // must satisfy all rem_col exactly
                int need = -1;
                for (int j = 0; j < r; ++j) {
                    if (mk & (1 << j)) {
                        if (need == -1) need = rem_col[j];
                        else if (need != rem_col[j]) return;
                    } else if (rem_col[j] != 0) return;
                }
                if (need != rem_points) return;
                lb = ub = need;
            }
        }

        if (!ok_compat) {
            if (lb > 0) return;
            dfs_counts(idx + 1, ul, rem_sum_col);
            return;
        }
        if (lb > ub) return;

        // Branch on count from ub down to lb (or 0 first? down finds dense supports fast)
        for (int cnt = ub; cnt >= lb; --cnt) {
            if (cnt == 0) {
                dfs_counts(idx + 1, ul, rem_sum_col);
                continue;
            }
            // Add mk to union layers
            std::vector<std::pair<int, int>> added;
            for (int t = s - 2; t >= 1; --t) {
                for (int prev : ul.ors[t]) {
                    int nm = prev | mk;
                    if (!ul.seen[t + 1][nm]) {
                        ul.seen[t + 1][nm] = 1;
                        ul.ors[t + 1].push_back(nm);
                        added.emplace_back(t + 1, nm);
                    }
                }
            }
            if (!ul.seen[1][mk]) {
                ul.seen[1][mk] = 1;
                ul.ors[1].push_back(mk);
                added.emplace_back(1, mk);
            }

            active_masks.push_back(mk);
            active_counts.push_back(cnt);
            rem_points -= cnt;
            for (int j = 0; j < r; ++j) if (mk & (1 << j)) rem_col[j] -= cnt;

            dfs_counts(idx + 1, ul, rem_sum_col - cnt * mp);

            for (int j = 0; j < r; ++j) if (mk & (1 << j)) rem_col[j] += cnt;
            rem_points += cnt;
            active_counts.pop_back();
            active_masks.pop_back();

            for (auto it = added.rbegin(); it != added.rend(); ++it) {
                ul.seen[it->first][it->second] = 0;
                ul.ors[it->first].pop_back();
            }
        }
    }

    // Wait: for large (r=7, w<=3), pure mask-by-mask branching without column symmetry breaking explodes!
    // Use **McKay-style column-ordered support + canonical augmentation** OR **fixed degree-1/2 graph backtracking**!
    // Even better: when calling enumerate_fast(), we first try an exact **row-by-row/block-by-block** canonical
    // complement-matrix generator using Schönheim pruning and S_r canonical dedup!
    // Let's write a block-by-block complement set generator:
    //   Build r blocks B_0, B_1, ..., B_{r-1}, each a subset of {0..n-1} of size c = n - m!
    //   At step j (adding block B_j): we only care about the partition of points by their current mask in [0..j-1].
    //   That means choosing b_T in [0, count[T]] for each existing mask T in support!
    //   AND at step j, block B_j is a canonical extension of (B_0..B_{j-1})!
    //   That is LITERALLY Requeijo's canonical augmentation, super tiny and blazing fast!
    void run_block_by_block(int max_orbits_abort = 500000) {
        std::vector<std::pair<int, int>> init = {{0, n}}; // mask 0 has n points
        // States at level j: canonical S_j-orbits of (mask -> count) vectors where every block 0..j-1 has size c!
        // Represent a state canonically as sorted vector<(mask, count)>.
        using State = std::vector<std::pair<int, int>>;

        std::vector<State> layer;
        layer.push_back(init);

        auto canon_state = [&](const State& st, int j_cols) -> State {
            // Canonicalize under S_{j_cols}
            if (j_cols <= 1) return st;
            // For j_cols <= 7, iterate permutations? Wait 7! = 5040 is tiny for small layers;
            // optimize by only permuting columns with identical signatures!
            std::array<int, 16> sig{};
            for (const auto& [mk, cnt] : st) {
                int w = __builtin_popcount(mk);
                for (int b = 0; b < j_cols; ++b) {
                    if (mk & (1 << b)) sig[b] += cnt * (1 << (w * 3));
                }
            }
            // Wait: simple collision-free signature = sorted multiset of (w, cnt) incident to col b?
            // Just group cols by full sorted vector of (w, cnt) containing col b.
            std::vector<std::vector<std::pair<int, int>>> full_sig(j_cols);
            for (const auto& [mk, cnt] : st) {
                int w = __builtin_popcount(mk);
                for (int b = 0; b < j_cols; ++b) {
                    if (mk & (1 << b)) full_sig[b].emplace_back(w, cnt);
                }
            }
            for (int b = 0; b < j_cols; ++b) std::sort(full_sig[b].begin(), full_sig[b].end());
            std::vector<int> order(j_cols);
            for (int b = 0; b < j_cols; ++b) order[b] = b;
            std::sort(order.begin(), order.end(), [&](int a, int b) {
                return full_sig[a] < full_sig[b];
            });
            // Group equal signatures
            std::vector<std::pair<int, int>> groups;
            for (int i = 0; i < j_cols; ) {
                int j = i + 1;
                while (j < j_cols && full_sig[order[j]] == full_sig[order[i]]) ++j;
                groups.emplace_back(i, j);
                i = j;
            }
            // Permute only within each group!
            State best;
            std::vector<int> perm(j_cols); // old -> new
            auto apply = [&]() -> State {
                State ns;
                ns.reserve(st.size());
                for (const auto& [mk, cnt] : st) {
                    int nmk = 0;
                    for (int b = 0; b < j_cols; ++b) {
                        if (mk & (1 << b)) nmk |= (1 << perm[b]);
                    }
                    ns.emplace_back(nmk, cnt);
                }
                std::sort(ns.begin(), ns.end());
                return ns;
            };
            // Recursive enumeration of permutations within groups
            std::vector<int> cur_order = order;
            std::function<void(size_t)> rec = [&](size_t gi) {
                if (gi == groups.size()) {
                    for (int new_b = 0; new_b < j_cols; ++new_b) {
                        perm[cur_order[new_b]] = new_b;
                    }
                    State cand = apply();
                    if (best.empty() || cand < best) best = std::move(cand);
                    return;
                }
                auto [l, rr] = groups[gi];
                std::sort(cur_order.begin() + l, cur_order.begin() + rr);
                do {
                    rec(gi + 1);
                } while (std::next_permutation(cur_order.begin() + l, cur_order.begin() + rr));
            };
            rec(0);
            return best;
        };

        auto is_partial_valid = [&](const State& st, int j_cols) -> bool {
            // Check covering condition with (r - j_cols) remaining blocks!
            int rem_blocks = r - j_cols;
            // Every mask T has |T| <= max_union[1]
            // And for any u <= s distinct masks in st, popcount(OR) <= max_union[u]
            // (where max_union[s] = r - 1).
            // Wait: if rem_blocks == 0, every u <= s distinct masks must have OR != full_mask.
            // Even when rem_blocks > 0, no u <= s distinct masks can already have popcount > max_union[u]!
            // (Wait: if popcount(OR of u masks) > max_union[u], adding more blocks can only keep/increase popcount!)
            int K = (int)st.size();
            for (int i = 0; i < K; ++i) {
                if (__builtin_popcount(st[i].first) > max_union[1]) return false;
            }
            if (rem_blocks == 0) {
                // Exact check: no <= s distinct masks OR to full_mask
                // (Wait: if K < s, still check all K masks!)
                std::function<bool(int, int, int)> bad = [&](int idx, int chosen, int cur_or) -> bool {
                    if (cur_or == full_mask) return true;
                    if (chosen == s || idx == K) return false;
                    // Prune: even if remaining bits all get filled? Just simple recursion for small K
                    if (bad(idx + 1, chosen, cur_or)) return true;
                    if (bad(idx + 1, chosen + 1, cur_or | st[idx].first)) return true;
                    return false;
                };
                if (bad(0, 0, 0)) return false;
            } else {
                // Check max_union[1..s] on masks seen so far (if any subset of u <= s masks exceeds max_union[u], dead!)
                std::function<bool(int, int, int)> bad = [&](int idx, int chosen, int cur_or) -> bool {
                    if (chosen >= 1 && __builtin_popcount(cur_or) > max_union[chosen]) return true;
                    if (chosen == s || idx == K) return false;
                    if (bad(idx + 1, chosen, cur_or)) return true;
                    int next_or = cur_or | st[idx].first;
                    if (next_or != cur_or) {
                        if (bad(idx + 1, chosen + 1, next_or)) return true;
                    }
                    return false;
                };
                if (bad(0, 0, 0)) return false;
            }
            return true;
        };

        for (int j = 0; j < r; ++j) {
            std::set<State> next_set;
            int bit = 1 << j;
            int rem_after = r - (j + 1);
            for (const auto& st : layer) {
                int K = (int)st.size();
                // Choose x[0..K-1] with 0 <= x[i] <= cap[i], sum(x) == c
                // where cap[i] = st[i].second if popcount(st[i].first) < max_union[1] else 0!
                std::vector<int> cap(K, 0);
                std::vector<int> suff_cap(K + 1, 0);
                // Also precompute which indices are compatible with already-chosen masks (light pruning)
                for (int i = 0; i < K; ++i) {
                    if (__builtin_popcount(st[i].first) < max_union[1]) {
                        cap[i] = std::min(c, st[i].second);
                    }
                }
                for (int i = K - 1; i >= 0; --i) suff_cap[i] = suff_cap[i + 1] + cap[i];
                if (suff_cap[0] < c) continue;

                // Even tighter: check if any mask in st MUST be extended? No, a point doesn't have to miss block j.
                // Maintain chosen counts and union layers of size 1..s (masks in st after possibly adding bit).
                std::vector<int> x(K, 0);
                // Note: if st has too many identical points in mask 0, they are all interchangeable.
                // Fast check inside DFS: keep list of new masks created so far (those with x[i] > 0 have st[i].first | bit;
                // those with x[i] < st[i].second keep st[i].first).
                // Quick pre-check: can we add `bit` to mask T at all? Only if T | bit doesn't violate max_union with existing masks!
                // Wait: existing masks remain if x[i] < st[i].second, or disappear if x[i] == st[i].second.
                // Safe fast check: we test full `is_partial_valid` at the leaf, plus fast pair check when x[i] > 0 against masks guaranteed to stay?
                // Simple: test `st[i].first | bit` against `max_union[1]` (already done in cap[i]) and test ORs of chosen-positive masks!
                //Wait: for any 2 masks A, B with x[a]>0 and x[b]>0, (A|bit)|(B|bit) = (A|B|bit) must have popcount <= max_union[2]!
                std::vector<int> chosen_new_masks;

                std::function<void(int, int)> bt = [&](int i, int rem) {
                    if (rem == 0) {
                        State ns;
                        ns.reserve(K + 4);
                        for (int idx = 0; idx < K; ++idx) {
                            int stay = st[idx].second - x[idx];
                            if (stay > 0) ns.emplace_back(st[idx].first, stay);
                            if (x[idx] > 0) ns.emplace_back(st[idx].first | bit, x[idx]);
                        }
                        std::sort(ns.begin(), ns.end());
                        // Merge identical masks if any
                        State merged;
                        for (const auto& kv : ns) {
                            if (!merged.empty() && merged.back().first == kv.first) {
                                merged.back().second += kv.second;
                            } else {
                                merged.push_back(kv);
                            }
                        }
                        if (is_partial_valid(merged, j + 1)) {
                            next_set.insert(canon_state(merged, j + 1));
                        }
                        return;
                    }
                    if (i == K || rem > suff_cap[i]) return;

                    // Quick check: if we assign x[i] > 0, new mask is nm = st[i].first | bit
                    int nm = st[i].first | bit;
                    int lo_need = std::max(0, rem - suff_cap[i + 1]);
                    int hi_take = std::min(rem, cap[i]);

                    // Sound incompatibility check against already chosen_new_masks (all of which WILL exist in merged!)
                    bool can_pos = (hi_take > 0);
                    if (can_pos && s >= 2) {
                        for (int prev : chosen_new_masks) {
                            if (__builtin_popcount(prev | nm) > max_union[2]) {
                                can_pos = false;
                                break;
                            }
                        }
                    }
                    // Also check: if nm is added, for s == 3 check triples with chosen_new_masks
                    if (can_pos && s >= 3) {
                        for (size_t a = 0; a < chosen_new_masks.size() && can_pos; ++a) {
                            int ab = chosen_new_masks[a] | nm;
                            for (size_t b = a + 1; b < chosen_new_masks.size(); ++b) {
                                if (__builtin_popcount(ab | chosen_new_masks[b]) > max_union[3]) {
                                    can_pos = false;
                                    break;
                                }
                            }
                        }
                    }
                    if (can_pos && s >= 4) {
                        for (size_t a = 0; a < chosen_new_masks.size() && can_pos; ++a) {
                            int a1 = chosen_new_masks[a] | nm;
                            for (size_t b = a + 1; b < chosen_new_masks.size() && can_pos; ++b) {
                                int a2 = a1 | chosen_new_masks[b];
                                for (size_t d = b + 1; d < chosen_new_masks.size(); ++d) {
                                    if (__builtin_popcount(a2 | chosen_new_masks[d]) > max_union[4]) {
                                        can_pos = false;
                                        break;
                                    }
                                }
                            }
                        }
                    }

                    if (!can_pos) {
                        if (lo_need > 0) return;
                        x[i] = 0;
                        bt(i + 1, rem);
                        return;
                    }

                    // Try 0 if allowed
                    if (lo_need == 0) {
                        x[i] = 0;
                        bt(i + 1, rem);
                    }
                    chosen_new_masks.push_back(nm);
                    for (int take = std::max(1, lo_need); take <= hi_take; ++take) {
                        x[i] = take;
                        bt(i + 1, rem - take);
                    }
                    chosen_new_masks.pop_back();
                    x[i] = 0;
                };

                bt(0, c);
            }
            layer.assign(next_set.begin(), next_set.end());
            std::cerr << "Level " << (j + 1) << "/" << r << ": " << layer.size() << " canonical partial states\n";
            if ((int)layer.size() > max_orbits_abort) {
                std::cerr << "ABORT: layer exceeded " << max_orbits_abort << "\n";
                return;
            }
        }

        for (const auto& st : layer) {
            std::vector<int> key;
            for (const auto& [mk, cnt] : st) {
                key.push_back(mk);
                key.push_back(cnt);
            }
            canon_solutions.insert(std::move(key));
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " n m s r [out_file]\n";
        return 1;
    }
    Solver sol;
    sol.n = std::stoi(argv[1]);
    sol.m = std::stoi(argv[2]);
    sol.s = std::stoi(argv[3]);
    sol.r = std::stoi(argv[4]);
    sol.c = sol.n - sol.m;
    sol.full_mask = (1 << sol.r) - 1;
    sol.max_union.assign(sol.s + 1, sol.r - 1);
    for (int t = 1; t <= sol.s; ++t) {
        int lb = (t == sol.s) ? 1 : schonheim(sol.n - t, sol.m - t, sol.s - t);
        sol.max_union[t] = std::min(sol.r - 1, sol.r - lb);
    }
    std::cerr << "Enumerating (" << sol.n << "," << sol.m << "," << sol.s << ") with r=" << sol.r
              << " (c=" << sol.c << "), max_union=";
    for (int t = 1; t <= sol.s; ++t) std::cerr << sol.max_union[t] << (t == sol.s ? "\n" : ",");

    sol.run_block_by_block();

    std::cout << "ORBITS " << sol.canon_solutions.size() << "\n";
    std::ostream* out = &std::cout;
    std::ofstream fout;
    if (argc >= 6) {
        fout.open(argv[5]);
        out = &fout;
    }
    int idx = 0;
    for (const auto& key : sol.canon_solutions) {
        if (argc >= 6) {
            for (size_t i = 0; i < key.size(); i += 2) {
                if (i) (*out) << " ";
                (*out) << key[i] << ":" << key[i + 1];
            }
            (*out) << "\n";
        }
        if (idx < 10) {
            std::cerr << "  orbit " << idx << ": ";
            for (size_t i = 0; i < key.size(); i += 2) {
                if (i) std::cerr << " ";
                std::cerr << key[i] << ":" << key[i + 1];
            }
            std::cerr << "\n";
        }
        ++idx;
    }
    return 0;
}
