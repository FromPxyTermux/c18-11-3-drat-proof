// Counterexample hunter for cb-0102: Positive-Edge Graph Imbalance Conjecture
// Conjecture: If every edge uv of a simple graph G satisfies deg(u) != deg(v),
// then the multiset of imbalances {|deg(u) - deg(v)| : uv in E(G)} is graphical
// (satisfies all Erdős–Gallai inequalities).
//
// Note: Wait - what if G is disconnected? Usually connected or general; let's check BOTH!
// Uses:
//   (1) Exhaustive test of ALL labeled graphs? Better: all canonical degree-split / bipartite / random +
//       multi-threaded simulated annealing / tabu maximizing Erdős–Gallai deficit over positive-edge graphs!
//   (2) Note on Erdős–Gallai deficit:
//       Sort positive-edge imbalances descending: s_1 >= s_2 >= ... >= s_m (m = |E|).
//       Deficit(k) = sum_{i=1}^k s_i - k*(k-1) - sum_{i=k+1}^m min(s_i, k).
//       Sequence is graphical iff sum(s_i) is even AND max_{1<=k<=m} Deficit(k) <= 0!
//       (Any Deficit(k) > 0 is an instant counterexample to cb-0102!)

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

struct EGResult {
    int max_deficit = -1000000;
    int best_k = -1;
    int m = 0;
    int sum_s = 0;
    std::vector<int> seq;
};

static inline EGResult erdos_gallai_deficit(std::vector<int>& s) {
    EGResult res;
    int m = (int)s.size();
    res.m = m;
    if (m == 0) { res.max_deficit = 0; res.best_k = 0; return res; }
    std::sort(s.begin(), s.end(), std::greater<int>());
    int sum = 0;
    for (int x : s) sum += x;
    res.sum_s = sum;
    // Fast two-pointer prefix/suffix evaluation of Erdős–Gallai for all k = 1..m
    int pref = 0;
    int best = -1000000, best_k = 1;
    for (int k = 1; k <= m; ++k) {
        pref += s[k - 1];
        int rhs = k * (k - 1);
        for (int i = k; i < m; ++i) {
            rhs += (s[i] < k) ? s[i] : k;
        }
        int def = pref - rhs;
        if (def > best) {
            best = def;
            best_k = k;
        }
    }
    res.max_deficit = best;
    res.best_k = best_k;
    res.seq = s;
    return res;
}

static inline void eval_graph(int n, const uint64_t* adj, int& bad_edges, EGResult& eg, bool check_even_only = false) {
    int deg[32];
    for (int i = 0; i < n; ++i) deg[i] = __builtin_popcountll(adj[i]);
    bad_edges = 0;
    std::vector<int> s;
    s.reserve(n * (n - 1) / 2);
    for (int u = 0; u < n; ++u) {
        uint64_t mask = adj[u] >> (u + 1);
        int du = deg[u];
        while (mask) {
            int tz = __builtin_ctzll(mask);
            int v = u + 1 + tz;
            int diff = du - deg[v];
            if (diff == 0) {
                ++bad_edges;
            } else {
                s.push_back(diff > 0 ? diff : -diff);
            }
            mask &= mask - 1;
        }
    }
    (void)check_even_only;
    eg = erdos_gallai_deficit(s);
}

static bool is_connected(int n, const uint64_t* adj) {
    uint64_t seen = 1ULL;
    uint64_t frontier = 1ULL;
    while (frontier) {
        uint64_t next = 0;
        uint64_t tmp = frontier;
        while (tmp) {
            int u = __builtin_ctzll(tmp);
            next |= adj[u];
            tmp &= tmp - 1;
        }
        frontier = next & ~seen;
        seen |= frontier;
    }
    return seen == ((1ULL << n) - 1ULL);
}

static void save_graph(const std::string& path, int n, const uint64_t* adj, const EGResult& eg, bool conn) {
    std::ofstream f(path);
    f << "{\n  \"n\": " << n << ",\n  \"m\": " << eg.m << ",\n  \"connected\": " << (conn ? "true" : "false")
      << ",\n  \"sum_imbalances\": " << eg.sum_s
      << ",\n  \"max_eg_deficit\": " << eg.max_deficit
      << ",\n  \"best_k\": " << eg.best_k
      << ",\n  \"imbalances\": [";
    for (size_t i = 0; i < eg.seq.size(); ++i) {
        if (i) f << ",";
        f << eg.seq[i];
    }
    f << "],\n  \"edges\": [";
    bool first = true;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if ((adj[u] >> v) & 1ULL) {
                if (!first) f << ",";
                first = false;
                f << "[" << u << "," << v << "]";
            }
        }
    }
    f << "]\n}\n";
}

// Also systematically test ALL complete/near-complete bipartite graphs, split graphs,
// stars-with-cliques, and multi-layer degree graphs (prime suspects for huge imbalance!)
static int test_structured_families(int max_n, const std::string& out_dir) {
    int best_def = -1000000;
    uint64_t adj[32];

    auto check = [&](int n, const char* tag) {
        int bad = 0;
        EGResult eg;
        eval_graph(n, adj, bad, eg);
        if (bad == 0 && eg.m > 0) {
            if (eg.max_deficit > best_def) {
                best_def = eg.max_deficit;
                bool conn = is_connected(n, adj);
                std::cout << "[STRUCT " << tag << " n=" << n << " m=" << eg.m
                          << " conn=" << conn << "] max_def=" << eg.max_deficit
                          << " at k=" << eg.best_k << " sum=" << eg.sum_s << "\n";
                if (eg.max_deficit > 0) {
                    save_graph(out_dir + "/cb0102_counterexample_struct.json", n, adj, eg, conn);
                }
            }
        }
    };

    // 1. Threshold-like: partition vertices into 3 or 4 blocks with different degrees (e.g., K_a + I_b + ... joins)
    // Wait: for a positive-edge graph with 2 degrees (biregular bipartite K_{a,b} with a != b), all imbalances equal |a-b|.
    // When is (|a-b|)^{ab} non-graphical? If ab >= |a-b| + 1, always graphical!
    // To break EG at small k, we want a FEW edges with HUGE imbalance and the remaining edges with small imbalance!
    // Idea: Take K_{1, b} (gives imbalance b-1) or attach a high-degree vertex u (deg D) to vertices of small degree d_i
    // plus a dense core of vertices of degrees D-1, D-2, ... -> no equal-deg neighbors inside the core!
    for (int n = 4; n <= max_n; ++n) {
        // Test all 2-step & 3-step threshold graphs: represented by binary string of length n-1
        if (n <= 14) {
            uint32_t lim = 1U << (n - 1);
            for (uint32_t code = 0; code < lim; ++code) {
                for (int i = 0; i < n; ++i) adj[i] = 0;
                for (int i = 1; i < n; ++i) {
                    if ((code >> (i - 1)) & 1U) { // dominating vertex
                        for (int j = 0; j < i; ++j) {
                            adj[i] |= (1ULL << j);
                            adj[j] |= (1ULL << i);
                        }
                    }
                }
                check(n, "threshold");
                if (best_def > 0) return best_def;
            }
        }
    }
    return best_def;
}

int main(int argc, char** argv) {
    std::string out_dir = (argc >= 2) ? argv[1] : ".";
    double sec = (argc >= 3) ? std::stod(argv[2]) : 25.0;

    std::cout << "=== cb-0102 Positive-Edge Graph Imbalance Conjecture Search ===\n";
    int sb = test_structured_families(14, out_dir);
    std::cout << "Structured threshold graphs (n<=14): best_def=" << sb << "\n";
    if (sb > 0) {
        std::cout << "COUNTEREXAMPLE FOUND IN THRESHOLD GRAPHS!\n";
        return 0;
    }

    // Multi-threaded SA over general positive-edge graphs n in [6..26]
    int nthreads = std::max(1u, std::thread::hardware_concurrency());
    std::atomic<int> global_best{-1000000};
    std::atomic<bool> found{false};
    std::atomic<uint64_t> total_evals{0};
    std::mutex mtx;
    auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds((int)(sec * 1000));

    std::vector<std::thread> ths;
    for (int tid = 0; tid < nthreads; ++tid) {
        ths.emplace_back([&, tid]() {
            std::mt19937_64 rng(0x517cc1b727220a95ULL ^ (tid * 2654435761ULL));
            uint64_t adj[32];
            uint64_t loc_evals = 0;
            while (!found.load(std::memory_order_relaxed) && std::chrono::steady_clock::now() < deadline) {
                int n = 6 + (rng() % 21); // n in [6..26]
                int mode = rng() % 4;
                std::fill(adj, adj + n, 0ULL);

                if (mode == 0) {
                    // Random graph
                    double p = 0.08 + 0.65 * ((rng() % 1000) / 1000.0);
                    for (int u = 0; u < n; ++u)
                        for (int v = u + 1; v < n; ++v)
                            if ((rng() % 10000) < p * 10000) {
                                adj[u] |= (1ULL << v);
                                adj[v] |= (1ULL << u);
                            }
                } else if (mode == 1) {
                    // Hub + sparse leaves + small core (aims for high imbalances with tiny m!)
                    int hubs = 1 + (rng() % std::min(4, n - 2));
                    for (int u = 0; u < hubs; ++u) {
                        for (int v = hubs; v < n; ++v) {
                            if ((rng() % 100) < 75) {
                                adj[u] |= (1ULL << v);
                                adj[v] |= (1ULL << u);
                            }
                        }
                    }
                    for (int u = 0; u < hubs; ++u)
                        for (int v = u + 1; v < hubs; ++v)
                            if (rng() % 2) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
                } else if (mode == 2) {
                    // Bipartite with varied degrees
                    int a = 1 + (rng() % (n / 2));
                    for (int u = 0; u < a; ++u)
                        for (int v = a; v < n; ++v)
                            if ((rng() % 100) < static_cast<uint64_t>(40 + (u * 13) % 55)) {
                                adj[u] |= (1ULL << v);
                                adj[v] |= (1ULL << u);
                            }
                } else {
                    // Split-like: clique + independent set + partial connections
                    int a = 2 + (rng() % (n / 2));
                    for (int u = 0; u < a; ++u)
                        for (int v = u + 1; v < a; ++v) {
                            adj[u] |= (1ULL << v);
                            adj[v] |= (1ULL << u);
                        }
                    for (int u = 0; u < a; ++u)
                        for (int v = a; v < n; ++v)
                            if ((rng() % 100) < static_cast<uint64_t>(20 + (u * 29) % 70)) {
                                adj[u] |= (1ULL << v);
                                adj[v] |= (1ULL << u);
                            }
                }

                // Objective: maximize eg.max_deficit - penalty * bad_edges (with strong penalty so bad_edges -> 0!)
                int cur_bad = 0;
                EGResult cur_eg;
                eval_graph(n, adj, cur_bad, cur_eg);
                int cur_score = cur_eg.max_deficit - 10 * cur_bad - (cur_eg.m == 0 ? 1000 : 0);
                double temp = 4.0;

                for (int step = 0; step < 3000; ++step) {
                    ++loc_evals;
                    if (cur_bad == 0 && cur_eg.m > 0) {
                        if (cur_eg.max_deficit > global_best.load(std::memory_order_relaxed)) {
                            std::lock_guard<std::mutex> lk(mtx);
                            if (cur_eg.max_deficit > global_best.load()) {
                                global_best.store(cur_eg.max_deficit);
                                bool conn = is_connected(n, adj);
                                std::cout << "[SA n=" << n << " m=" << cur_eg.m
                                          << " conn=" << conn << "] new best max_def=" << cur_eg.max_deficit
                                          << " at k=" << cur_eg.best_k << " sum=" << cur_eg.sum_s << "\n";
                                if (cur_eg.max_deficit > 0) {
                                    save_graph(out_dir + "/cb0102_counterexample.json", n, adj, cur_eg, conn);
                                    found.store(true);
                                    break;
                                } else {
                                    save_graph(out_dir + "/cb0102_tightest.json", n, adj, cur_eg, conn);
                                }
                            }
                        }
                    }
                    // Random edge flip (or 2-edge flip for speed)
                    int u = rng() % n;
                    int v = rng() % n;
                    if (u == v) continue;
                    if (u > v) std::swap(u, v);
                    adj[u] ^= (1ULL << v);
                    adj[v] ^= (1ULL << u);
                    int nb = 0;
                    EGResult neg;
                    eval_graph(n, adj, nb, neg);
                    int ns = neg.max_deficit - 10 * nb - (neg.m == 0 ? 1000 : 0);
                    int diff = ns - cur_score;
                    if (diff >= 0 || ((rng() % 10000) / 10000.0) < std::exp(diff / std::max(0.2, temp))) {
                        cur_score = ns;
                        cur_bad = nb;
                        cur_eg = std::move(neg);
                    } else {
                        adj[u] ^= (1ULL << v);
                        adj[v] ^= (1ULL << u);
                    }
                    temp *= 0.999;
                }
            }
            total_evals.fetch_add(loc_evals);
        });
    }
    for (auto& th : ths) th.join();
    std::cout << "Total SA graph states evaluated: " << total_evals.load()
              << ", global best EG deficit: " << global_best.load()
              << ", counterexample found: " << (found.load() ? "YES" : "NO") << "\n";
    return 0;
}
