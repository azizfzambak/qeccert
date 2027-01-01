# Is the model wrong about its own confidence, or does the chip produce harder shots? (d=5, 10 cycles)

The 2024 105-qubit chip, 4 patches, X and Z, 400,000 shots, all used before: exploratory.

## Plan (written before any number below was computed)

- Q: rates fitted on the other half of the shots, as in `../../decoder-switch-trial/refit_runs`. Model shots: the 400,000 of `memory_check`, drawn again with the same seeds.
- Every shot, real and model, goes to the beam (width 1000, eps 1e-6, theta 0.2). Decision a_Q: the heavier class. e_Q: the share of the lighter class.
- Per shot: gap = failures(real) - failures(model) = C + B - R, with
  C = failures(real) - sum of e_Q over the real shots (**miscalibration**),
  B = sum of e_Q over the real shots - sum of e_Q over the model shots (**harder syndromes**),
  R = failures(model) - sum of e_Q over the model shots (must be 0 within noise; it checks the masses).
- **Reading, fixed now:** share of C in C + B above 2/3: mainly miscalibration, look for missing or misrated mechanisms. Below 1/3: mainly harder syndromes. Otherwise both.
- Interval: 95 % bootstrap over blocks of 500 consecutive shots within each experiment.
- Also shown: observed against predicted failures by e_Q class, and per experiment.
- C is not an upper bound of what a better decoder can gain, and B is not recoverable as such.
- Logical outcomes are used only to count failures. Checks before the full run: the regenerated model shots must equal the saved event counts; masses on the weakest 15 % must equal the saved ones.

### Change of the plan, before the main run

A trial on the first 4,000 shots of one experiment (q4_7, X) was used to test the program. It showed: real 104 failures, 79.9 predicted; model 50 failures, 52.1 predicted. It also showed that the beam needs about 47 ms per shot and core here, not 10, and that a narrower beam is no way out: it makes the posteriors too confident (sum of e_Q 77 at width 300, 63 at width 60, against 80). Changed for this reason only:

- **Stratified sample instead of every shot.** The weakest 15 % of the shots by the matching signal (they carry most of the sum) all have a posterior, real ones from the saved runs. Of the other 85 %, a random fifth (fixed seed) goes to the beam and is weighted by 5.
- The decisions are now exactly those behind 11,357 and 5,615: beam on the weakest 15 %, correlated matching on the rest. e_Q(s) is the mass share of the class **not** chosen. The identity gap = C + B - R holds for any fixed decision rule. All failures are counted, none sampled.
- Added check: width 4,000 on some shots, to see whether width 1,000 is itself too confident.
- The bootstrap (blocks of 500 consecutive shots) includes the sampling of the 85 %.

## Result

**Both, with harder syndromes the larger part.** Of the extra failures of the chip, 39 % [36, 41] are miscalibration and 61 % harder syndromes; 35 % and 65 % after a rough correction for the check below. The fixed reading is "both", but close to its lower edge of 1/3.

| 400,000 shots each | real chip | model Q |
|---|---|---|
| failures counted | 11,357 | 5,635 |
| failures predicted by Q | 9,073 | 5,454 |

| | failures |
|---|---|
| gap | 5,722 [5,475, 5,974] |
| C, miscalibration | 2,284 [2,095, 2,484] |
| B, harder syndromes | 3,619 [3,471, 3,770] |
| R, check | 181 [50, 317] |

- **The check is not perfect.** R should be 0. The beam of width 1000 predicts about 3 % too few failures even on its own model. On 200 shots width 4000 raised the prediction by 1.7 %, so pruning explains at least a part. Raising the real prediction by the same 3.3 % gives C = 1,980 and a share of 0.35.
- The share lies between 0.33 and 0.46 in all eight experiments.
- **On doubtful shots the model is right about itself**: where it gives its decision a risk of 0.3 to 0.5, failures are 1.00 to 1.08 times the prediction. **On confident shots it is wrong**: below 0.05 risk, 1,143 predicted and 2,356 counted (model shots: 872 and 954). That is 1,213 of the 2,284. Even there most decisions are right, so changing the decision of a whole risk class would gain nothing.

Added after these numbers were seen (`after.py`):

- **Harder does not mean more detection events.** Weighting the model shots to the real distribution of event counts explains only 6 % of B (four experiments whose model shots are the same as before). The arrangement of the events differs, not their number.
- Counted and predicted failures stay level over ten consecutive parts of the runs; no trend within a run is seen.

## What it means

- C / (failures of the chip) = 20 % (17 % corrected) is **not** a strict ceiling for a better decoder, and it is not a forecast. To gain it, a decoder would have to tell which confident shots are wrong. Shown so far by others: about 3 %.
- The pattern (confident but wrong, same event count, no trend in time) fits fixed local mechanisms that the model lacks or rates too low. Such mechanisms would raise C and B together. Leakage of one or two rounds would look similar. Neither was tested.

## Differences from the plan

- On four experiments (Z basis) the fit ended at slightly different rates than on the earlier machine, which shifted the sampler: new model shots from practically the same model. Hence 5,635 instead of 5,615 model failures. The planned equality check was dropped there; the real decisions are identical everywhere.
- One experiment (q4_7, Z) first stopped at that equality check and was run after the others.

Files: `calibration.py` -> `runs/`, `split.py` -> `result.txt`, `after.py` -> `result_after.txt`. The programs need `google_run.py`, `fast.py`, `beam.cpp` and `refit_parity.py` (as `refit.py`) of `decoder-switch-trial`.
