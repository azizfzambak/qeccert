# Proven limits on the 200,000 shots of the published exact count (plan, written before the run, 2026-12-31)

**Why.** The planned confirmation on 16,000 shots had too little power. Cao et al. (arXiv 2602.19722) report 5,797 failures of exact decoding with the published rates on the 200,000 odd-numbered
shots of the eight distance-5 experiments with ten cycles. A review proposes to compute our proven limits on exactly these shots, so that no sampling error is left between the two numbers.

**Shots.** All shots with odd index (0-based numbering of the published files) of the eight experiments, 25,000 each. Nothing is selected.

**What is already known.** The count 5,797, and from 24,000 shots an estimate of about 2.57 % for the mean proven limit. So an excess is expected. The run is not a blind test; it replaces an estimate by proven limits.

**Run.** qecref 0.6.0, one stage without early stop `15,1,10000,1e-7,1`; again with `17,1,30000,1e-8,1` where the proven upper limit on the risk is more than 0.005 above the value from the kept sums.
The decision is that of the first stage (the class with more kept mass); the smaller of the two upper limits counts.

**Main statistic.** k = failures of these decisions; p = P(sum of independent Bernoulli(u_i) >= k), computed as before with every rounding in the safe direction.
**Reading.** p < 0.001: the published model, taken as exact and with independent shots, is rejected on these shots. Otherwise the paper keeps "likely but not settled".

**Checks and secondary results.**
1. k against 5,797. Certified decisions are the exact ones, so k can differ only through uncertified shots. A larger difference means other shots or other rates and is looked for first.
2. Dependence: the variance of block sums of (failure - predicted) for blocks up to 5,000 shots of an experiment, against random order; the excess is also given in standard errors enlarged by the largest ratio found.
3. The same test without the shots of the data set, on which the excess was first noticed.
4. Per experiment, and per class of predicted risk (limits 0.001, 0.01, 0.05, 0.1, 0.2, 0.3): expected at most, counted.
