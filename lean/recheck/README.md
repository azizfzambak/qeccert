# A proven program that decides which logical class is more likely

`Recheck.lean` (core Lean 4, no Mathlib) contains a decision program and the proof that it is right:

    theorem check_sound (ms : List Mech) (n s a : Nat) (h : Hint)
        (hc : checkSorted (prepare ms) n s a h = true) :
        classWeight ms s (1 - a) < classWeight ms s a

    theorem risk_sound (ms : List Mech) (n s a r : Nat) (h : Hint)
        (hc : riskSorted (prepare ms) n s a h = some r) :
        ppt * classWeight ms s (1 - a) ≤ r * (classWeight ms s a + classWeight ms s (1 - a))

The first says that the decision is right. The second bounds the risk: under the model, given the detection events, the class other than `a` has at most the probability `r / 10^12` (`ppt = 10^12`).

`classWeight` is the sum over all choices of mechanisms that give the detection events `s` and the logical value, in exact integers (`weight_eq_sum`).
The model is taken literally: `error(0.00123)` is the fraction 123/100000. Both theorems hold for every hint `h`: the hints say which parities to track and where to prune, and bad ones can only make the program fail.
No `sorry`, no `native_decide`; `#print axioms` (last lines of the file) lists `propext`, `Classical.choice`, `Quot.sound`.

| File | Role | Trusted? |
|---|---|---|
| `Recheck.lean` | definition, program, proof | checked by the Lean kernel |
| `Main.lean` | reads model, detection events and hints; calls the program | yes, tested by `test_recheck.py` |
| `hints.cpp` | finds the hints (uses `reference/native/common.h`) | no |

Trusted besides `Main.lean`: the Lean kernel (proof), the Lean compiler, its runtime and the big-number library (execution).

Use, with Lean 4.37.1 on the PATH:

    bash build.sh
    ./hints MODEL SHOTS > shots.h           # SHOTS: one line "id losing_class number_of_events event..." per shot
    ./recheck model.dem detection_events.b8 shots.h
    ./recheck --risk model.dem detection_events.b8 shots.h
    python test_recheck.py ./recheck ./hints ../../reference/dataset

Output: shot, class, `proven` or `not`, milliseconds. Hints `-1` mean that none were found; leave those lines out. `hints MODEL SHOTS 6 8 0.9995` tries larger settings, `hints MODEL SHOTS 0 6 0 0.002` tries until the risk limit is within about 0.002.

A message `Error: index out of bounds` on the error stream is harmless: the search for a free slot in the hash index gave up at the end of the index, and the state is kept without being merged with an equal one. Lean defines the result of such an access, and the theorem covers it.

Results on the certified data set: `results/reference/recheck/` (decisions), `results/reference/risk/` (risk limits) (`memory`: the program ran out of memory, nothing is proven).
