# Risk limits proven in Lean for the data set (plan, written before the run, 2026-12-31)

**Why.** Reviews of draft 2: the proven Lean program confirmed decisions, not the upper limits u_i on the risk that enter the test of Section 5.1.
**Program.** `recheck --risk`: the same compiled computation, with the theorem `risk_sound`: if it prints r, then Z(other class) <= r / 10^12 * (Z(0) + Z(1)), whatever the advice.
**Shots.** All 8,000 distance-5 shots of the data set, the 3 open ones included. Class: the decision in the data set.
**Advice.** `hints MODEL SHOTS 0 6 0 0.002`: the first of seven settings whose limit is estimated to be within 0.002 of the kept value, otherwise the largest setting.
**Compared.** (1) Every proven limit has to be at least the lower limit of the C++ enclosure (default and tight run). One violation means an error in a program and is looked for first.
(2) Sum of the limits against the C++ sum 209.4, and p for the 250 failures with the Lean limits. The Lean program lacks the weighted relaxation, so its sum will be larger.
