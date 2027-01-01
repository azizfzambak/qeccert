# 10,000 certified shots of a surface-code experiment

For 10,000 shots of Google Quantum AI's 105-qubit chip, this data set holds the **most likely logical decision under the published error model**, with
proven bounds, next to the decisions of six decoders. Use it to test a decoder against the best possible decision without computing that decision yourself.

| | |
|---|---|
| Codes | four distance-5 patches and one distance-7 patch, X and Z basis, 10 cycles: ten sets of 1,000 shots |
| Choice of shots | random, from the 50,000 of each experiment (NumPy `default_rng(11)`, without replacement) |
| Error model | Google's `rl_optimized` prior, the one that Google's three decoders used, too |
| Certified | 7,997 of 8,000 shots at distance 5, 1,935 of 2,000 at distance 7 |

## Test your decoder

```sh
qecref compare d7_at_q6_7_X_r10/certificates.csv mine=my_predictions.b8 --actual d7_at_q6_7_X_r10/obs_flips_actual.b8
```

Decode `detection_events.b8` with `model.dem` first; `my_predictions.b8` holds one flip per shot in the same order. If your decoder uses other error rates,
the comparison still says how often it departs from the best decision *for this model*, not that it is wrong to do so.

## Files of each set

| File | Content |
|---|---|
| `model.dem` | error model, unchanged from Google |
| `detection_events.b8`, `obs_flips_actual.b8` | detection events and true flips of the chosen shots (Stim's `b8` format) |
| `google_shot_numbers.txt` | row of each shot in Google's files, from 0 |
| `certificates.csv` | decision, status and bounds for each shot, columns explained in [the tool's README](../README.md) |
| `predicted_google_*.b8` | Google's published predictions: correlated matching, Harmony, Libra |
| `predicted_pymatching.b8` | PyMatching 2.4.0 without correlations |
| `predicted_qecref_*.b8` | the fast decoder of this project, two settings |

`SHA256SUMS` has the hash of every file, `build.py` makes the whole set from Google's archive, `summary.py` the tables below and `summary.json`.

## Results

| d=5 | shots | certified | median s | mean s |
|---|---|---|---|---|
| `d5_at_q4_7_X_r10` | 1000 | 1000 | 0.09 | 0.16 |
| `d5_at_q4_7_Z_r10` | 1000 | 999 | 0.09 | 0.20 |
| `d5_at_q6_5_X_r10` | 1000 | 999 | 0.09 | 0.16 |
| `d5_at_q6_5_Z_r10` | 1000 | 1000 | 0.08 | 0.13 |
| `d5_at_q6_9_X_r10` | 1000 | 1000 | 0.09 | 0.21 |
| `d5_at_q6_9_Z_r10` | 1000 | 999 | 0.07 | 0.30 |
| `d5_at_q8_7_X_r10` | 1000 | 1000 | 0.07 | 0.19 |
| `d5_at_q8_7_Z_r10` | 1000 | 1000 | 0.07 | 0.17 |

| d=5, 8,000 shots | proven optimal | proven not optimal | no proof | expected failures, estimate (proven) | avoidable, estimate (proven) | observed failures |
|---|---|---|---|---|---|---|
| google_correlated_matching | 7871 | 126 | 3 | 251.4 (220.0 to 608.7) | 56.2 (32.5 to 62.4) | 303 |
| google_harmony | 7929 | 68 | 3 | 212.8 (188.4 to 577.1) | 17.6 (10.2 to 21.4) | 290 |
| google_libra | 7939 | 58 | 3 | 206.9 (183.3 to 572.0) | 11.8 (7.1 to 14.4) | 270 |
| pymatching | 7677 | 320 | 3 | 400.4 (352.0 to 740.7) | 205.2 (141.8 to 217.0) | 429 |
| qecref_accurate | 7991 | 6 | 3 | 195.3 (172.8 to 561.5) | 0.1 (0.1 to 0.2) | 253 |
| qecref_main | 7986 | 11 | 3 | 195.7 (173.1 to 561.8) | 0.5 (0.3 to 0.7) | 256 |
| reference | 7997 | 0 | 3 | 195.2 (172.6 to 561.3) | 0 | 250 |

| d=7 | shots | certified | median s | mean s |
|---|---|---|---|---|
| `d7_at_q6_7_X_r10` | 1000 | 968 | 1.43 | 13.48 |
| `d7_at_q6_7_Z_r10` | 1000 | 967 | 1.38 | 12.30 |

| d=7, 2,000 shots | proven optimal | proven not optimal | no proof | expected failures, estimate (proven) | avoidable, estimate (proven) | observed failures |
|---|---|---|---|---|---|---|
| google_correlated_matching | 1929 | 6 | 65 | 29.9 (16.5 to 434.2) | 8.3 (1.3 to 39.7) | 36 |
| google_harmony | 1929 | 6 | 65 | 25.8 (15.6 to 433.3) | 4.2 (0.9 to 38.3) | 33 |
| google_libra | 1935 | 0 | 65 | 23.5 (13.5 to 431.2) | 1.9 (0.0 to 35.0) | 29 |
| pymatching | 1896 | 39 | 65 | 58.9 (35.9 to 453.5) | 37.2 (12.0 to 67.7) | 54 |
| qecref_accurate | 1935 | 0 | 65 | 21.8 (13.1 to 430.8) | 0.1 (0.0 to 34.2) | 31 |
| qecref_main | 1935 | 0 | 65 | 21.8 (13.1 to 430.8) | 0.1 (0.0 to 34.2) | 31 |
| reference | 1935 | 0 | 65 | 21.7 (13.0 to 413.7) | 0 | 33 |

*Proven optimal*: the decision is certified and the decoder took it. Expected failures are those of the model for exactly these detection events: an
estimate, and in brackets a proven interval, which is wide because work on a shot stops once its decision is proven. The seconds were measured
with four shots at the same time on four cores.

What the tables show:

- At distance 5 the published decoders depart from the best decision for this model on 0.7 % (Libra) to 1.6 % (correlated matching) of the shots.
  Matching without correlations does so on 4 %.
- **The reference itself fails more often than the model expects**: 250 against an estimate of 195 at distance 5 (4.5 standard deviations) and 33 against
  22 at distance 7 (2.8). That part of the failures belongs to the model, not to the decoder. The estimates are not proven, see above.
- At distance 7 the certified shots are the easier ones: 12 of the 33 failures of the reference are among the 65 open shots. The table therefore says little
  about how the best decoders differ there.

## Limits

- Certified means most likely under the published model, not correct on the chip. The method is proven in Lean, the program is tested, see [the tool's README](../README.md).
- `open` shots have a decision without proof. Do not count a decoder as wrong there.
- One length, 10 cycles, and a single distance-7 patch.
- Few failures were observed, so differences between good decoders in the last column are mostly chance. Larger paired comparisons need Google's full data.

## Source and license

Derived from: Google Quantum AI, *Data for "Quantum error correction below the surface code threshold"*, Zenodo (2024),
[doi:10.5281/zenodo.13273331](https://doi.org/10.5281/zenodo.13273331), file `google_105Q_surface_code_d3_d5_d7.zip`, licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Changes: a random selection of shots was cut out of the detection events, true flips and published predictions; the certificates and the predictions of PyMatching
and of qecref were added. Google was not involved in this data set and does not endorse it.

This data set is licensed under CC BY 4.0 as well. Please cite both Google's data and this repository.
