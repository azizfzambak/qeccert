"""Leaves that the generators need on two families with a proven lower bound (weights doubled).

First the boxes of LowerBound.lean: at least 2^k leaves. Then a chain whose shortest path changes k times along the path between two models,
with the other boundary just above the shortest path: at least (k + 1) / 3 leaves for trees with mixes.

    python theory/chain.py KMAX
"""
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "python"))
import pm_duals  # noqa: E402
import qectool as q  # noqa: E402


def chain(k, w):
    e = [q.Mechanism((i // 2, i // 2 + 1), (), 2 * w) for i in range(2 * k)]
    return q.Model(k + 1, 1, (*e, q.Mechanism((k,), (), 2), q.Mechanism((k,), (0,), 10)))


for k in range(1, int(sys.argv[1]) + 1):
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        q.write_inputs(out, chain(k, 0), [[0]], [[]], None, chain(k, 10))
        pm_duals.certify_robust(out, 1 << 20)
        code, text, err = q.check(out)
        assert code == 0, err or text
        lines = (out / "cert.txt").read_text(encoding="utf-8").splitlines()
        print(k, "mechanisms", 2 * k + 2, "leaves", sum(x.startswith("w ") for x in lines), "bytes", sum(len(x) + 1 for x in lines), *text.splitlines()[0].split()[1:])


def bends(k, end):
    """At place i one mechanism has weight 4 (k + 1) x and the other 4 i, for x = 0 at the first and x = 1 at the second model."""
    e = [q.Mechanism((i // 2, i // 2 + 1), (), 8 * (k + 1) * end if i % 2 else 8 * (i // 2 + 1)) for i in range(2 * k)]
    return q.Model(k + 1, 1, (*e, q.Mechanism((k,), (), 0), q.Mechanism((k,), (0,), 4)))


for k in range(1, 3 * int(sys.argv[1]) + 1, 3):
    with tempfile.TemporaryDirectory() as t:
        out = Path(t)
        q.write_inputs(out, bends(k, 0), [[0]], [[]], None)
        for i in (0, 1):
            (out / f"g{i}.dem").write_text(bends(k, i).text(), encoding="utf-8", newline="\n")
        flags = pm_duals.certify_span(out, [("g0.dem", True), ("g1.dem", True)], 1 << 16)
        code, text, err = q.check(out, *flags)
        assert code == 0, err or text
        leaves = sum(x.startswith("m ") for x in (out / "cert.txt").read_text(encoding="utf-8").splitlines())
        assert text.split()[1] != "holds" or 3 * leaves >= k + 1
        print("changes", k, "leaves", leaves, "bound", -(-(k + 1) // 3), *text.splitlines()[0].split()[1:])
