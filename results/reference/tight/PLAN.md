# Proven upper limit on the failures the model expects (plan, written before the run, 2026-12-28)

**Gap.** The certified reference fails 250 times on the 8,000 d=5 shots of the `qecref` data set; the model expects about 195. The 195 is an estimate:
the proven interval of the data set (172.6 to 561.3) contains 250, because work on a shot stops once its decision is proven.

**Run.** Same shots, model, program (qecref 0.6.0) and decisions; only the effort differs. One stage without early stop, `15,1,10000,1e-7,1`, for all
8,000 shots. Shots whose upper limit on the failure probability is still more than 0.001 above the value from the kept sums are run again with `17,1,30000,1e-8,1`.
For every shot the smallest proven upper limit counts, including the one of the data set.

**Statistic.** q_i = proven upper limit on the probability, under the model and given the detection events, that the reference decision of shot i is wrong.
Under the model, failures given the events are independent with probabilities at most q_i, so P(at least 250 failures) is at most the tail of the
Poisson-binomial law with the q_i. Exact convolution. All 8,000 shots, including the 3 open ones.
Reading: tail below 0.001: the published model, taken as exact, is rejected by a proven bound. Otherwise the text keeps "estimate".

**Known before.** The number 250 and the estimate 195 were known. The q_i do not use logical outcomes. One test, d=5 only; at d=7 the bounds are not
expected to be tight enough (65 open shots).
