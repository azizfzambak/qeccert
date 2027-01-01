# Certificates against an exact contraction on hardware shots (plan, written before the run, 2026-12-30)

**Why.** Both reviews of draft 1 ask for a check of the certificates by an independent algorithm on hardware data.

**Program.** `exact.cpp`: full contraction of the detector error model, no state is ever discarded and no backward bound exists. It was written before the
certifier for another question (robust-ml-trial/full_frontier.cpp, 25 December 2026, itself tested against rational enumeration); the only change is a rescaling by powers of two.
It uses another order of the detectors (found by annealing, at most 25 open, tables of 2^26 numbers), and all operations round downwards.
A mechanism costs at most two roundings (product and sum are fused, the odds are rounded twice more), so an exact weight Z lies in [v, v (1 + 2^-23)^(3 n)], n the number of
mechanisms, plus what is lost by underflow (tables are rescaled so that this is far below the other terms). That is a relative width of 1.4e-3.

**Shots.** 63 shots per d=5 experiment, drawn with numpy default_rng(20261230) from the data set, 504 in all, and the 3 open shots.

**Statistic.** For both classes the interval [v, v (1 + 1.4e-3)] has to meet the certificate's [K (1-1e-9), K + C]; the more likely class has to be the certified one whenever the two exact intervals do not overlap.
**Reading.** One violation means an error in one of the two programs and will be looked for before anything else. The open shots get their decision from the exact weights (both roundings are run there); they stay "open" in the data set.
