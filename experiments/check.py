"""Check connected subcubic graphs in headerless graph6 from nauty geng."""
from collections import Counter
import sys


def check(line):
    n = line[0] - 63
    assert 1 <= n <= 62 and len(line) == 1 + (n*(n-1)//2 + 5)//6
    adj = [set() for _ in range(n)]
    edges = []
    bit = 0
    for v in range(n):
        for u in range(v):
            if (line[1 + bit//6] - 63) & (32 >> (bit % 6)):
                adj[u].add(v)
                adj[v].add(u)
                edges.append((u, v))
            bit += 1
    deg = [len(row) for row in adj]
    assert max(deg) <= 3
    if max(deg) < 3:
        return 'path_or_cycle'

    # BFS from each vertex, independently of any tree or profile bound.
    def eccentricity(root):
        seen = {root}
        frontier = {root}
        distance = 0
        while len(seen) < n:
            frontier = set().union(*(adj[u] for u in frontier)) - seen
            assert frontier
            seen.update(frontier)
            distance += 1
        return distance

    r = min(map(eccentricity, range(n)))
    gap60 = sum(120 // (deg[u] + deg[v]) for u, v in edges) - 60*r
    k = len(edges) - n + 1
    c = n - 2*r
    leaves = deg.count(1)
    if c == 1 and leaves >= 3:
        assert k == 0
    if c == 1 and leaves >= 2 and k >= 2:
        assert sum(deg[u] == deg[v] == 3 for u, v in edges) >= 3
    assert gap60 >= max(4, 12*c - 18)
    # A tree with just one degree-three vertex consists of three arms.
    fork = (k == 0 and deg.count(3) == 1 and n % 2 == 1 and
            sum(deg[v] == 1 for v in adj[deg.index(3)]) == 2)
    assert (gap60 == 4) == fork
    return 'equality' if fork else 'strict'


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run without -O so that all checks are enabled.')
    stats = Counter()
    for raw in sys.stdin.buffer:
        try:
            stats[check(raw.strip())] += 1
        except AssertionError:
            print('Failed on', raw, file=sys.stderr)
            raise
    if not stats:
        sys.exit('No graph6 input')
    print(sum(stats.values()), stats['path_or_cycle'], stats['strict'], stats['equality'])
