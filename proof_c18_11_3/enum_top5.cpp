#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using namespace std;

int main(int argc, char** argv) {
    auto t0 = chrono::steady_clock::now();
    // 26 subsets of {0,1,2,3,4} of size >= 2
    vector<int> subs;
    for (int sz = 2; sz <= 5; ++sz) {
        for (int m = 0; m < 32; ++m) {
            if (__builtin_popcount(m) == sz) subs.push_back(m);
        }
    }
    // Note subs[0] == 0b00011 == {0, 1}!
    const int N = (int)subs.size(); // 26
    uint32_t compat[26] = {0};
    int bit_has[26][5] = {{0}};
    uint32_t suffix_has_bit[27][5] = {{0}};

    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            if (subs[i] & subs[j]) compat[i] |= (1u << j);
        }
        for (int b = 0; b < 5; ++b) bit_has[i][b] = (subs[i] >> b) & 1;
    }
    for (int i = N - 1; i >= 0; --i) {
        for (int b = 0; b < 5; ++b) {
            suffix_has_bit[i][b] = suffix_has_bit[i + 1][b] | (bit_has[i][b] ? (1u << i) : 0u);
        }
    }

    // S_5 permutations for exact canonicalization
    int mask_to_idx[32];
    fill(mask_to_idx, mask_to_idx + 32, -1);
    for (int i = 0; i < N; ++i) mask_to_idx[subs[i]] = i;

    vector<array<int, 26>> s5_maps;
    array<int, 5> perm = {0, 1, 2, 3, 4};
    do {
        array<int, 26> mp{};
        for (int i = 0; i < N; ++i) {
            int nm = 0;
            for (int b = 0; b < 5; ++b) if ((subs[i] >> b) & 1) nm |= (1 << perm[b]);
            mp[i] = mask_to_idx[nm];
        }
        s5_maps.push_back(mp);
    } while (next_permutation(perm.begin(), perm.end()));

    array<uint8_t, 26> counts{};
    uint64_t raw_count = 0;
    set<array<uint8_t, 26>> canon_orbits;

    auto record_sol = [&]() {
        ++raw_count;
        array<uint8_t, 26> best{};
        bool first = true;
        for (const auto& mp : s5_maps) {
            array<uint8_t, 26> cur{};
            for (int i = 0; i < N; ++i) if (counts[i]) cur[mp[i]] = counts[i];
            if (first || cur > best) {
                best = cur;
                first = false;
            }
        }
        canon_orbits.insert(best);
    };

    // Remember: n_2 = 1 + n_4 + 2*n_5 >= 1 ALWAYS!
    // Since S_5 is transitive on all 10 2-subsets, WITHOUT LOSS OF GENERALITY counts[0] >= 1!
    auto dfs = [&](auto& self, int idx, int rem_n, int d0, int d1, int d2, int d3, int d4, uint32_t allowed) -> void {
        if (rem_n == 0) {
            if (d0 == 10 && d1 == 10 && d2 == 10 && d3 == 10 && d4 == 10) record_sol();
            return;
        }
        if (idx == N) return;
        if (d0 + rem_n < 10 || d1 + rem_n < 10 || d2 + rem_n < 10 || d3 + rem_n < 10 || d4 + rem_n < 10) return;
        // Also if d_b < 10, at least one allowed subset in idx..N-1 MUST contain bit b!
        if (d0 < 10 && !(allowed & suffix_has_bit[idx][0])) return;
        if (d1 < 10 && !(allowed & suffix_has_bit[idx][1])) return;
        if (d2 < 10 && !(allowed & suffix_has_bit[idx][2])) return;
        if (d3 < 10 && !(allowed & suffix_has_bit[idx][3])) return;
        if (d4 < 10 && !(allowed & suffix_has_bit[idx][4])) return;

        // Option 0: counts[idx] = 0 (only allowed for idx > 0 because WLOG counts[0] >= 1!)
        if (idx > 0) {
            self(self, idx + 1, rem_n, d0, d1, d2, d3, d4, allowed);
        }
        if ((allowed >> idx) & 1u) {
            int b0 = bit_has[idx][0], b1 = bit_has[idx][1], b2 = bit_has[idx][2], b3 = bit_has[idx][3], b4 = bit_has[idx][4];
            int max_c = rem_n;
            if (b0) max_c = min(max_c, 10 - d0);
            if (b1) max_c = min(max_c, 10 - d1);
            if (b2) max_c = min(max_c, 10 - d2);
            if (b3) max_c = min(max_c, 10 - d3);
            if (b4) max_c = min(max_c, 10 - d4);
            // Note ALSO Lemma: can any point q have |S_q| == 5? Wait: even without restricting max_c, check!
            // Actually wait: can two points have the SAME 2-subset {a,b}? Yes! Wait: if S_q = S_s = {0,1}, S_q & S_s = {0,1} != empty!
            uint32_t next_allowed = allowed & compat[idx];
            for (int c = 1; c <= max_c; ++c) {
                counts[idx] = static_cast<uint8_t>(c);
                self(self, idx + 1, rem_n - c, d0 + c*b0, d1 + c*b1, d2 + c*b2, d3 + c*b3, d4 + c*b4, next_allowed);
            }
            counts[idx] = 0;
        }
    };

    dfs(dfs, 0, 17, 0, 0, 0, 0, 0, (1u << N) - 1u);
    auto t1 = chrono::steady_clock::now();
    double dt = chrono::duration<double>(t1 - t0).count();

    cout << "Raw solutions (with S_1={0,1} WLOG): " << raw_count << "\n";
    cout << "*** EXACT NON-ISOMORPHIC 5x18 TOP-HALF CONFIGURATIONS (S_5 x S_17 orbits): "
         << canon_orbits.size() << " *** (elapsed " << dt << "s)\n";

    const string out_path = (argc > 1) ? argv[1] : "top5_orbits.txt";
    ofstream out(out_path);
    if (!out.is_open()) {
        cerr << "Error: cannot open " << out_path << " for writing\n";
        return 1;
    }
    for (const auto& orb : canon_orbits) {
        // Print 17 column masks in 0..31
        bool first = true;
        for (int i = 0; i < N; ++i) {
            for (int c = 0; c < orb[i]; ++c) {
                if (!first) out << " ";
                out << subs[i];
                first = false;
            }
        }
        out << "\n";
    }
    cout << "Wrote " << canon_orbits.size() << " orbits to " << out_path << "\n";
    return 0;
}
