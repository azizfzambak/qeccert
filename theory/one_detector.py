"""One fired detector: decide a box with two shortest-path computations, and check the short certificate (paper, Section on one fired detector).

    python theory/one_detector.py CASES SEED

The graph has boundary vertices b0 and b1; detector s = 0 fired and `no flip` is predicted, so inside faults are the s-b0 joins and outside faults
the s-b1 joins. Compared with enumeration of all faults on small random graphs.
"""
import heapq
import random
import sys


def distances(n, edges, w, source, cap=None):
    """Dijkstra. With `cap`, a vertex whose best offer exceeds its cap keeps that offer as value but passes nothing on."""
    adj = [[] for _ in range(n)]
    for (a, b), x in zip(edges, w):
        adj[a].append((b, x)); adj[b].append((a, x))
    d, heap = [float("inf")] * n, [(0, source)]
    d[source] = 0
    while heap:
        x, v = heapq.heappop(heap)
        if x > d[v] or (cap is not None and x > cap[v]):
            continue
        for u, y in adj[v]:
            if x + y < d[u]:
                d[u] = x + y; heapq.heappush(heap, (x + y, u))
    return d


def accepts(n, edges, lo, hi, s, b0, b1, upper, pi):
    """The check: `upper` is realised by paths to b0, `pi` bounds outside faults from below, and pi(s) > upper(s)."""
    inf = float("inf")
    nb = [[] for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        nb[a].append((b, j)); nb[b].append((a, j))
    # every finite value above 0 is reached by an edge from a smaller one or belongs to a chain of zero edges that ends at such a vertex
    ok, todo = {b0}, [b0]
    while todo:
        v = todo.pop()
        for u, j in nb[v]:
            if u not in ok and upper[u] >= upper[v] + hi[j]:
                ok.add(u); todo.append(u)
    if upper[b0] != 0 or any(upper[v] < inf and v not in ok for v in range(n)):
        return False
    if pi[b1] > 0 or not pi[s] > upper[s]:
        return False
    return all(pi[v] > upper[v] or pi[u] <= pi[v] + lo[j] for v in range(n) for u, j in nb[v])


def truth(n, edges, lo, hi, s, b0, b1):
    """Smallest over outside faults of the largest corner value over inside faults; positive exactly when the decision holds."""
    sides = ([], [])
    for f in range(1 << len(edges)):
        deg = [0] * n
        for j, (a, b) in enumerate(edges):
            if f >> j & 1:
                deg[a] ^= 1; deg[b] ^= 1
        if all(deg[v] == (v == s) for v in range(n) if v not in (b0, b1)):
            sides[deg[b1]].append(f)
    val = lambda F, W: sum(lo[j] for j in range(len(edges)) if F >> j & 1 and not W >> j & 1) - sum(hi[j] for j in range(len(edges)) if W >> j & 1 and not F >> j & 1)
    return min((max((val(F, W) for W in sides[0]), default=-float("inf")) for F in sides[1]), default=float("inf")) > 0


def main(cases, seed):
    r = random.Random(seed)
    count = [0, 0]
    refused = 0
    while sum(count) < cases:
        n = r.randint(4, 7)
        s, b0, b1 = 0, n - 2, n - 1
        edges = [(a, b) for a in range(n) for b in range(a + 1, n) if r.random() < 0.55 and (a, b) != (b0, b1)]
        if not 3 <= len(edges) <= 12:
            continue
        lo = [r.randint(0, 6) for _ in edges]
        hi = [x + r.choice([0, 0, 1, 3, 8]) for x in lo]
        upper = distances(n, edges, hi, b0)
        pi = distances(n, edges, lo, b1, upper)
        if upper[s] == float("inf"):
            continue
        holds, real = pi[s] > upper[s], truth(n, edges, lo, hi, s, b0, b1)
        assert holds == real, (edges, lo, hi)
        assert accepts(n, edges, lo, hi, s, b0, b1, upper, pi) == real
        count[real] += 1
        # any numbers that pass the check are a proof
        for _ in range(5):
            up = [x + r.choice([0, 0, 1, 2]) for x in upper]
            p = [x + r.choice([-2, -1, 0, 0, 0, 1, 3]) for x in pi]
            if accepts(n, edges, lo, hi, s, b0, b1, up, p):
                assert real
            else:
                refused += 1
    print(f"cases {cases}, holds {count[1]}, fails or ties {count[0]}, altered certificates refused {refused}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
