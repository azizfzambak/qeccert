# Lean decoder, version 2: plan

Written on 2026-12-27, after development on 10- and 30-cycle shots, before any 70-cycle shot was downloaded for this work. Not changed afterwards.

**What changed since version 1** (`lean2.cpp`): the shot is cut into independent segments wherever one set of open parities holds nearly all ranked mass; only uncertain segments are run again; connected parts are treated one after the other; belief propagation is layered (2 sweeps); a fallback exists when no state survives.

- **main**: `2 .625 0 9 100 1e-4 1e-3 2 500 1e-5 12`
- **accurate**: `2 .625 0 9 200 1e-5 1e-4 2 1000 1e-6 12`

Error rates from the 13-cycle calibration events, as before. The same settings at every distance.

**Development result that this must confirm** (d=7, 30 cycles, 40,000 used shots): wide decoder 1,876 failures, main 1,880, accurate 1,802, Libra 1,967.

**Main test: 70 cycles, first 20,000 shots per basis at d=7, first 10,000 per patch and basis at d=5.** Measure as in `../decoder-switch-trial/confirm.py`, paired 95 % interval. The wide decoder is run as in the earlier confirmation (windows 14/7 and 10/5, threshold 2, width 1000, eps 1e-6, theta 0.2).

1. accurate against the wide decoder: better if the whole interval lies below 1.
2. main against the wide decoder: not worse if the upper end is at or below 1.03.
3. accurate and main against Libra: better if the whole interval lies below 1.

d=7 first, then d=5. Each is computed once.

**Second, on the 50- and 90-cycle shots** (version 1 was scored on them, and its misses led to the segments; no setting of version 2 was chosen on them): both against Tesseract with the same rates and, when the other thread has finished its runs, against Guided Frontier (`whole`, same rates). Reported with this reservation.

**Speed**, one core, one job, same machine, same shots: correlated matching, Tesseract, wide decoder, Guided Frontier. **Scaling**: time per round of main at 90 cycles within 25 % of 50 cycles; simulation at d = 5, 7, 9, 11, p = 0.006, d rounds: less than 0.1 % of shots without a surviving state, and fewer failures than correlated matching (reported with counts).
