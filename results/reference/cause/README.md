# Search for the cause of the factor of two, continued (2026-12-27)

Follows `../calibration` and `../location`. All shots were used before: exploratory. Logical outcomes are only counted; nothing is fitted or chosen with them, so no split of the shots is needed for steps 1 to 3.

## Plan (written before any number below was computed)

Decoder here: correlated matching (PyMatching) with Q. It is fast, and it showed the same factor as our decoder (1.7 to 2.0). Q is always fitted to the detection events of the other half of the shots, model shots are drawn from Q and decoded with Q.

1. **Scan.** Distance 3 (five patches), 5 (four), 7 (one), X and Z, 1, 10, 30 and 110 rounds. a = -log(1 - 2 f) of the failure rate f, real and model. Written as a = start + rounds * slope.
   - Ratio of slopes growing with the distance: missing mechanisms that shorten the way to a logical error, or noise shared by many qubits.
   - Excess mainly in `start`, large at 1 round: preparation and readout.
   - Ratio growing with the number of rounds: something that accumulates.
2. **Logical flips without a decoder.** Mean sign of the logical outcome and of its product with detection events, real against Q. Q fixes these by its rates and the logical label of each mechanism. A clear misfit means wrong labels or mechanisms that detection events do not show.
3. **Do the measured extra correlations suffice?** `augment.py` adds the missing patterns of 2 to 4 detectors (found in one half of the events). Shots drawn from the larger model are decoded with Q. Reported: the share of the gap that they reproduce.
4. **The fit itself.** Already answered by `memory_check`: refitting to simulated shots and sampling again gave 5,580 failures against 5,615, so the fit alone does not halve the failures when the structure is right.

**Lead:** a cause counts as found if it reproduces at least one third of the extra failures at d=5, 10 rounds. Between 10 % and one third: a contribution.
**Stop:** at most one further step may follow from what 1 to 3 show. If no cause reaches one third after it, the search ends and the question is reported as open.

### The one further step (written after steps 1 and 2, before it was run)

Steps 1 and 2 showed: the ratio grows with the distance (d=3 1.5, d=5 1.8, d=7 2.3), and Q flips the logical value too rarely. In one place the reason was visible. In q6_5, X, the pair (6,8), (7,9) flips the logical value at about 0.0138 per round, in Q at 0.0040. The mechanism exists in the model, but Google's prior gives it only 0.0001, and our fit pulls every rate toward Google's with a relative width of 1. A mechanism that Google's prior has almost switched off therefore cannot come back, and others are raised in its place.

- **Question.** How much of the gap comes from this pull?
- **Change.** The width of the pull becomes the larger of Google's rate and an absolute floor F (as theta = -log(1 - 2p)); F = 0.0003, 0.001, 0.003, 0.01. Nothing else changes. F is chosen on detection events alone: the misfit of the parity means on the other half of the shots, averaged over the eight d=5 experiments at 10 rounds. All F are reported.
- **Measures.** Failures of matching and of our decoder on real shots (does the decoder improve?) and on shots from the new model (does the gap close?). Lead if at least one third of the gap closes.
- Fitted on one half of the shots, used on the other, as before. Real failures are counted once per F by matching; the beam runs only with the chosen F.
- Separately: the detector (8,10) in round 1 fires in 57 % of the shots (X, patches q6_9 and q8_7), Q gives it 7 to 8 %. The fit skips parity means below 0.05, so it never saw this. Tested on its own by giving that detector a rate of its own.

### Checks added after step 3 had given 29 to 31 % (before they were run)

The search for missing patterns picks what stands out, so chance could inflate it.
- **Null control:** the same search on shots drawn from Q, where nothing is missing. What it adds there is subtracted.
- **Threshold:** 3 standard errors instead of 4, and patterns above 5e-6 instead of 2e-5. Reported next to the planned value, which stays the main one.
- **Distance:** the same step at d=3 and d=7, 10 rounds. If missing patterns are the cause, they should also make the ratio grow with the distance.
- **Use for a decoder:** our decoder with the added patterns on the weakest 15 % of the real d=5 shots, against 11,357.

## Result

**One real part of the cause is found: correlated error patterns of 2 to 4 detectors that the model does not contain.** At d=5 they reproduce 31 % of the gap at the planned threshold, just under the one third fixed for a "lead", and 45 % at the lower threshold. The rest is open. Adding them to our decoder gives no significant gain.

**1. The gap grows with the distance, not with the number of rounds** (`result_scan.txt`, correlated matching)

| | d=3 | d=5 | d=7 |
|---|---|---|---|
| patches x bases | 10 | 8 | 2 |
| 10 rounds: failures real / Q | 8.18 / 5.46 % | 3.63 / 2.06 % | 1.66 / 0.73 % |
| ratio, 1 round | 1.85 [1.75, 1.95] | 2.27 [2.01, 2.56] | 2.78 [1.62, 4.76] |
| ratio, 10 rounds | 1.55 [1.53, 1.58] | 1.79 [1.74, 1.84] | 2.30 [2.10, 2.51] |
| ratio, 30 rounds | 1.53 [1.51, 1.55] | 1.74 [1.71, 1.77] | 2.27 [2.17, 2.38] |
| ratio, 110 rounds | 1.49 [1.46, 1.51] | 1.70 [1.68, 1.72] | not run |
| ratio per round | 1.55 | 1.71 | 2.27 |

Nothing accumulates. A start or readout effect exists (ratio higher at 1 round) but adds little over 10 rounds and more. d=7 is a single patch. The model therefore predicts too much gain from a larger code: failures per round fall from d=5 to d=7 by 1.70 on the chip and by 2.25 in the model (this decoder).

**2. The model flips the logical value too rarely** (`result_flips.txt`). T(L) is 1.35 on the chip and 1.21 in Q, higher on the chip in all eight experiments, although the total event rates agree in the six without a faulty detector. So detection events alone do not reveal the shortfall.

**3. Missing patterns** (`result_patterns.txt`; shots drawn from the larger model, decoded with the model before)

| 10 rounds | d=3 | d=5 | d=7 |
|---|---|---|---|
| gap, failures | 12,688 | 6,220 | 933 |
| reproduced, 4 s.e. (planned) | 5,478 +- 243, 43 % | **1,903 +- 135, 31 %** | 223 +- 41, 24 % |
| reproduced, 3 s.e. | 7,242, 57 % | 2,780, 45 % | 332, 36 % |
| null control, 4 / 3 s.e. | | -2 / -48 +- 128 | |

- The control is clean: where nothing is missing, nothing is found.
- More patterns pass a lower threshold and reproduce more, so 31 % is not the full share. How much weaker patterns add is not known.
- The share falls with the distance, so these patterns do **not** explain why the ratio grows.
- They belong to the chip: at d=5 more than half of the patterns found in X are found again in the separate Z run. Most join both check types in two consecutive rounds; the strongest sit around (9,9), (10,8), (8,8).
- The logical value of a pattern is taken from the likeliest pair of known errors. It is an assumption.

**4. No decoder gain shown.** Our decoder with the added patterns (planned threshold) makes 11,284 failures against 11,357: -73 +- 94, 0.6 % fewer, not significant. This agrees with the result at d=7. Matching gets worse (14,774 against 14,377). Explaining failures is not the same as avoiding them.

**5. The further step failed.** The pull toward Google's rates is not the cause: without it the gap closes by almost nothing (`floor.py`: model failures at d=5 stay at about 8,200, real ones at about 14,400). The local misfit in q6_5 that suggested it became smaller but did not vanish.

**6. A side finding.** Detector (8,10) fires in 57 % of the shots in round 1 (X, q6_9 and q8_7), and (5,11) in 35 to 49 % (Z, q6_9 and d=7). Q does not contain this. Giving them their own rate changes matching failures by about 1 % in those experiments, together with the floor.

## End of the search

By the rule fixed before: the planned value stays below one third and the one further step is used up. The search ends here. **Open:** at least half of the gap at d=5, and why the ratio grows with the distance. Candidates left are weaker or larger patterns (five and more detectors) and leakage of a single round. Finding them needs more shots per setting, or leakage flags.

## Differences from the plan

- The 3 s.e. threshold, the null control, the other distances and the decoder run were added after the first value (29 to 31 %) was seen. The decoder ran with the planned threshold only.
- d=7 with 110 rounds was not run in the scan.
- `floor.py` ran for the five experiments without a noisy detector; its floor of 0.001 was then used for all in `steps.py`.
- Used from Google's archive: events, outcomes and the published model. No outcome was used to fit or choose anything.
