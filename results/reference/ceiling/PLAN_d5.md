# Plan, written before the d=5 run (2026-12-27)
Shots: the 1,000 + 1,000 shots per basis of `pruning-bound-trial` (d5_at_q4_7, 10 cycles, seed 11), published rates. Used before, also with logical outcomes, so the test is exploratory.
1. Passes: all odds times s for s = 1, 1/1.05, 1.05, 1/1.1, 1.1. One stage 15,1,10000,1e-7,1 (no early stop).
2. Shots whose bound is still loose (upper bound of q more than 5 % and more than 1e-4 above the kept-mass value) or that are uncertified are repeated with 18,1,60000,1e-8,1; the better bound of each side is used.
3. d = most likely class at s = 1. t = upper(Z_w at hi)/lower(Z_c at lo), q_max = t/(1+t).
4. Ceilings: Clopper-Pearson for P(U), empirical Bernstein for ceiling 2, both 95 %.
5. Task 5c: exact Poisson-binomial tail, level 0.05 for each c, on certified shots (as asked) and, as a second test, on all shots.

Changes after the first stage was seen (they concern tightness only, every bound stays valid):
- Second stage only where pruning adds more than 0.001 to q_max (416, 766, 1,132 shots); the rest adds at most 0.5 failures to each sum.
- Setting 17,1,30000,1e-8,1; the pass at the lower rates is not repeated, its kept mass is already a good lower bound.
