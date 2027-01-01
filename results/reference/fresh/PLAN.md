# The same test on shots that were never certified (plan, written before the run, 2026-12-30)

**Why.** Reviews of draft 1: the excess of 250 failures against at most 209.4 was shown on the shots on which it had first been seen. A repetition on other shots is asked for.

**Shots.** d=5, ten cycles, the same eight experiments and the same model: 2,000 shots per experiment, 16,000 in all, drawn with numpy default_rng(20261230) from the 49,000 shots that are not in the data set.
d=7: 250 per basis, drawn the same way, for coverage only.

**What "fresh" means.** No certificate has been computed for these shots and their failures have never been counted separately. But earlier, exploratory work counted the failures of other decoders on all
400,000 shots of these experiments and found about twice as many as in simulations of a fitted model. So an excess is expected; the run asks whether the proven form of it repeats.

**Run.** qecref 0.6.0. (1) Default effort: decisions and coverage. (2) d=5 only, as in `tight-run`: one stage without early stop, `15,1,10000,1e-7,1`, for all shots; again with `17,1,30000,1e-8,1` where the upper limit
is more than 0.001 above the value from the kept sums. For every shot the smallest proven upper limit u_i counts.

**Main statistic (one test).** k = failures of the reference decisions on the 16,000 shots, open ones included; p = P(sum of independent Bernoulli(u_i) >= k), by convolution with every operation rounded up.
**Reading.** p < 0.001: the proven excess is confirmed on other shots. Otherwise the paper says that it did not repeat at this size. Either way the result is reported.

**Secondary, no conclusion rests on them.** Expected failures (proven limits) and count per experiment; how many of the eight counts lie above their upper limit; coverage at default effort for d=5 and d=7.
Dependence between shots, on the data set and these shots together: the variance of sums of (failure - predicted probability) over blocks of neighbouring shots, against the variance under independence, with a permutation test.
