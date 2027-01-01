"""Compare certified_beam output with exact class masses.
usage: python3 check_exact.py OUTPUT_PREFIX WORKERS EXACT
EXACT: json list (d=5: held.json / more.json made from robust-ml-trial) with 'z' and 'ml' per shot, in the order the
shots were split round robin over WORKERS files OUTPUT_PREFIX.0 ... Counts certified decisions that differ from the
exact most likely class ('wrong') and shots where a bound is on the wrong side of the exact mass ('violations')."""
import json, sys
pre, k, R = sys.argv[1], int(sys.argv[2]), json.load(open(sys.argv[3]))
n = c = wrong = viol = 0
for i in range(k):
    for line in open(f'{pre}.{i}'):
        t = line.split(); r = R[int(t[0]) * k + i]
        z = [float(t[1]), float(t[2])]; d = [float(t[3]), float(t[4])]; ok = t[5] == '1'
        n += 1; c += ok; wrong += ok and int(z[1] > z[0]) != r['ml']
        viol += any(z[j] * (1 - 1e-9) > r['z'][j] or z[j] + d[j] < r['z'][j] for j in (0, 1))
print(n, 'shots, certified', c, 'wrong', wrong, 'violations', viol)
