// Read a single order of connected, headerless graph6 from geng -c -D4.
// Test the conjectured sharp gap 1/5 and its equality cases independently.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    constexpr int unit = 840; // divisible by every possible degree sum
    long long checked = 0, ties = 0;
    int order = 0, best = 100000;
    string code, witness;
    while (cin >> code) {
        int n = code.front() - 63;
        if (n < 5 || n > 16 || (order && order != n) ||
            code.size() != size_t(1 + (n*(n-1)/2+5)/6))
            throw runtime_error("Unexpected graph6 input");
        order = n;
        array<unsigned,16> adj{};
        array<int,16> deg{};
        vector<pair<int,int>> edges;
        for (int j=1, bit=0; j<n; ++j) {
            for (int i=0; i<j; ++i, ++bit) {
                if ((code[1+bit/6]-63) & (32 >> (bit%6))) {
                    adj[i] |= 1u << j;
                    adj[j] |= 1u << i;
                    ++deg[i];
                    ++deg[j];
                    edges.emplace_back(i,j);
                }
            }
        }
        int maximum = *max_element(deg.begin(), deg.end());
        if (maximum < 4) continue;
        if (maximum > 4) throw runtime_error("Degree exceeds four");
        int radius = n;
        for (int i=0; i<n; ++i) {
            unsigned seen = 1u << i, layer = seen;
            int k = 0;
            while (seen != (1u << n)-1 && k < radius) {
                unsigned next = 0;
                for (; layer; layer &= layer-1) next |= adj[__builtin_ctz(layer)];
                layer = next & ~seen;
                if (!layer) throw runtime_error("Disconnected input");
                seen |= layer;
                ++k;
            }
            radius = min(radius,k);
        }
        int gap = -unit*radius;
        int shortArms = 0;
        for (auto [x,y] : edges) {
            gap += 2*unit/(deg[x]+deg[y]);
            shortArms += min(deg[x],deg[y]) == 1 && max(deg[x],deg[y]) == 4;
        }
        bool broom = n%2 == 0 && int(edges.size()) == n-1 &&
            count(deg.begin(),deg.end(),4) == 1 &&
            count(deg.begin(),deg.end(),3) == 0 && shortArms == 3;
        if (gap < unit/5 || (gap == unit/5) != broom) {
            cerr << "Counterexample " << code << " gap " << gap << "/" << unit << '\n';
            return 1;
        }
        ++checked;
        if (gap < best) {
            best = gap;
            witness = code;
            ties = 0;
        }
        if (gap == best) ++ties;
    }
    if (!checked) return 2;
    int divisor = gcd(best,unit);
    cout << order << " " << checked << " " << best/divisor << "/" << unit/divisor
         << " " << ties << " " << witness << '\n';
}
