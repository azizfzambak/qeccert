"""Rerouting certificates for matching models over a box (docs/FORMAT.md, line `r`).

    python reroute.py KMAX      the chain on which trees with packings need 2^k leaves

For one fired detector the certificate exists exactly when the decision holds. For more it may be missing although the decision holds.
"""
import heapq
import sys
import tempfile
from pathlib import Path

import qectool as q


def graph(model, used=(), unused=()):
    """Neighbours of every vertex: detectors, then `m` for the boundary at the observable, then `m + 1` for the other one."""
    m = model.m
    nb = [[] for _ in range(m + 2)]
    for j, e in enumerate(model.mechs):
        v = [*e.dets, *(m for _ in e.obs)]
        if len(v) > 2:
            raise ValueError("a mechanism with more than two ends")
        if v:
            a, b = (*v, m + 1)[:2]
            nb[a].append((b, j)); nb[b].append((a, j))
    return nb


def distances(nb, weight, source, stop=None, skip=()):
    """Shortest distances and the mechanism over which each vertex was reached. A vertex with a distance of at least `stop` is entered but not left."""
    d, over, heap = {source: 0}, {}, [(0, source)]
    order, done = [], set()
    while heap:
        x, v = heapq.heappop(heap)
        if v in done:
            continue
        done.add(v); order.append(v)
        if stop is not None and v in stop and x >= stop[v]:
            continue
        for u, j in nb[v]:
            if j not in skip and (u not in d or x + weight[j] < d[u]):
                d[u] = x + weight[j]; over[u] = j
                heapq.heappush(heap, (d[u], u))
    return d, over, order


def certificate(lo, hi, fired, flip, used=(), unused=()):
    """(gap, line) with the largest gap that a single rerouting leaf can prove, or None."""
    m = lo.m
    if flip and len(fired) % 2 == 0:
        return None
    bad, good = (m + 1, m) if flip else (m, m + 1)
    nb = graph(lo)
    l, h = [e.weight for e in lo.mechs], [e.weight for e in hi.mechs]
    D, over, order = distances(nb, [l[j] if j in used else h[j] for j in range(len(h))], good)
    if any(t not in D for t in fired):
        return None
    big = sum(h) + 1

    def attempt(gap):
        pi = distances(nb, l, bad, {v: x + gap for v, x in D.items()}, unused)[0]
        pot = [pi.get(v, 2 * big + gap) for v in range(m + 2)]
        return pot if all(pot[v] >= D[v] + gap for v in (*fired, good)) else None

    a, b = 0, 2 * big       # attempt(a) succeeds or a = 0, attempt(b) is not tried
    while b - a > 1:
        c = (a + b) // 2
        a, b = (c, b) if attempt(c) else (a, c)
    if a == 0:
        return None
    tree = [x for v in order[1:] for x in (v, over[v])]
    return a, f"r {q._counted(tree)} {q._counted(attempt(a))}"


def main(kmax):
    for k in range(1, kmax + 1):
        chain = lambda w: q.Model(k + 1, 1, (*(q.Mechanism((i // 2, i // 2 + 1), (), 2 * w) for i in range(2 * k)), q.Mechanism((k,), (), 2), q.Mechanism((k,), (0,), 10)))
        gap, line = certificate(chain(0), chain(10), [0], False)
        with tempfile.TemporaryDirectory() as t:
            out = Path(t)
            q.write_inputs(out, chain(0), [[0]], [[]], None, chain(10))
            head = ["qeccert 1", *(f"{n} {q.sha(out / f)}" for n, f in (("dem", "model.dem"), ("shots", "shots.txt"), ("upper", "upper.dem")))]
            (out / "cert.txt").write_text("\n".join([*head, "shot 0", f"branch {gap}", line, "end", ""]), encoding="utf-8", newline="\n")
            code, text, err = q.check(out)
            assert code == 0, err or text
            print(k, "mechanisms", 2 * k + 2, "bytes", len(line), *text.splitlines()[0].split()[1:])


if __name__ == "__main__":
    main(int(sys.argv[1]))
