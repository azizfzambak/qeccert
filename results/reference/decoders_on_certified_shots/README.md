# Tesseract and Guided Frontier on the certified shots

**Result (2026-12-28).** Guided Frontier takes a decision that is proven not optimal on 2 of 7,997 certified shots at d=5 and on none of 1,935 at d=7. Tesseract does so on 58 and 3. All decoders got the same error model as the certificates.

| proven not optimal | d=5, of 7,997 | d=7, of 1,935 |
|---|---|---|
| **Guided Frontier (`whole`)** | **2** | **0** |
| Frontier (side run) | 4 | 0 |
| qecref, accurate setting (ours) | 6 | 0 |
| qecref, main setting (ours) | 11 | 0 |
| **Tesseract (short beam)** | **58** | **3** |
| Tesseract (long beam, side run) | 58 | 3 |
| Libra (Google) | 58 | 0 |
| Harmony (Google) | 68 | 6 |
| Guided Frontier (`css`, side run) | 82 | 3 |
| Correlated matching (Google) | 126 | 6 |
| PyMatching, no correlations | 320 | 39 |

What it shows:

- **Guided Frontier is practically optimal for this model.** Its two misses are near ties: the better class has a probability of 50.1 % and 50.8 %. The failures it could still avoid are estimated at less than 0.1 in 8,000 shots.
- **Tesseract's misses come from its aim, not from a weak search.** It looks for the most likely single error, not the most likely class. A wider search (long beam) changed no decision. The estimated price is 8.5 avoidable failures at d=5, on about 195 expected ones.
- **Equal counts are not equal decisions.** Tesseract and Libra both miss 58 at d=5, but only 31 shots are the same, and Libra's misses cost more (11.8 against 8.5 avoidable failures, estimates).
- **The chip is worse than the model, whatever the decoder.** Guided Frontier fails 251 times at d=5, the reference 250 times, the model expects about 195.

**Open shots** (no proof: 3 at d=5, 65 at d=7) are not counted as errors. Guided Frontier differs from the reference's guess on 1 and 1 of them, Tesseract on 3 and 4. Observed failures on them at d=7: Guided Frontier 11, Tesseract 12, reference 12, Libra 8.

**Check of the certificates.** On four certified d=5 shots Guided Frontier or Frontier decided against the certificate. We gave these to Frontier, a program that is not ours, with ever wider pruning. On all four its decision changed to the certified one, and its class weights stayed inside the certified bounds (`result_check.txt`). So the certificates held, and the narrow pruning was wrong. The widened runs were not in the plan; the plan only said that the shots are looked at one by one.

**Limits.** 10 cycles, one d=7 patch, a single model. At d=7 the certified shots are the easier ones, so 0 against 3 says little there. "Not optimal" is relative to Google's `rl_optimized` model, not to the chip. Observed failures differ too little to rank good decoders. Times were not measured carefully: about 17 ms per shot (d=5) and 90 ms (d=7) for Guided Frontier, 26 and 120 ms for Tesseract.

**Files.** `result.txt`, `result.json` all counts; `result_check.txt` the check; `runs/` decisions per shot; `run.py`, `evaluate.py`, `check_frontier.py` programs; `plan_sha256.txt` hash of the plan as first written.

---

## Plan (written before any decoder was run on these shots, 2026-12-28)

**Question.** On how many shots is the decision of each decoder proven not to be the most likely one, next to the decoders already in the data set?

- **Shots and certificates.** The `qecref` data set, `reference/dataset/` of github.com/azizfzambak/qeccert, commit f43870a: ten sets of 1,000 random shots of Google's 105-qubit chip, 10 cycles. d=5: 7,997 of 8,000 certified. d=7: 1,935 of 2,000 certified. Hashes are checked before the run.
- **Model.** Both decoders get `model.dem` of each set, the model of the certificates, without its decomposition, mechanisms with equal symptoms merged. No learned rates: with other rates a disagreement could be a difference of models.
- **Main decoders.**
  - Tesseract 0.1.1.dev20261214041958, short-beam setting of its paper (beam 15, 16 orders).
  - Guided Frontier 1.1.2 (commit 9376bf4), default parameters, `whole` (all detectors in one sector).
- **Side runs**, reported as such: Tesseract long-beam (beam 20, 21 orders), Guided Frontier `css` (its fast two-sector split), the original Frontier (commit a7480eb, K 4,096, Delta 12).
- **Counts**, with `qecref compare` / `summary.py`: proven optimal, proven not optimal, no proof; expected and avoidable failures; observed failures. d=5 and d=7 separately, all sets of a distance together.
- **Certified and open shots are kept apart.** On open shots a difference from the reference is not an error; only the number of differences and the observed failures are given.
- **Cross-check of the certificates.** Every certified shot on which Guided Frontier or Frontier decides otherwise is looked at one by one: an independent program that finds more weight in the other class than the certificate allows would mean an error in our tool.
- **What Tesseract aims at.** It looks for the single most likely error, not the most likely class. A proven non-optimal decision of Tesseract is therefore not a fault of the program; it is the price of that aim (or of its search).
- **Low-confidence or non-converged shots** keep the decision the program returns, are counted, and are named.
- All runs are done once. Nothing is tuned on these shots.
