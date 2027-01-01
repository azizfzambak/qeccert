# qecref: a certified reference for quantum error-correction decoders

Your decoder predicts, for every shot, whether the logical observable flipped. **qecref tells you, shot by shot, whether that was the
most likely answer under your error model, and proves it where it can.** It needs a detector error model and detection events in
[Stim](https://github.com/quantumlib/Stim)'s formats, and nothing from inside your decoder.

| Question | Answer |
|---|---|
| Is my decoder optimal on this shot? | `certified` decision, equal to yours or not |
| How many failures could a better decoder avoid? | an estimate and a proven interval, over all shots, also the ones without proof |
| Is the decoder the problem, or the noise model? | if the *reference* fails much more often than the model expects, no better decoder for this model fixes it |

It is a tool for testing, not for real time: a shot takes from milliseconds to minutes.

## Install

Python 3.10 or newer, 64 bit, on Linux, Windows or macOS. No special processor is needed. On Linux with an ARM processor there are no ready-made
wheels, neither of qecref nor of Stim, so both are compiled during the installation, which takes long.

```sh
# from the wheels attached to a release: https://github.com/azizfzambak/qeccert/releases
pip install qecref-0.6.0-py3-none-....whl
# or from source, with g++ 12 or clang++ 14, or newer (on Windows: MinGW-w64)
pip install "git+https://github.com/azizfzambak/qeccert#subdirectory=reference"

qecref demo
```

## Use

```sh
qecref certify model.dem events.b8 -o certificates.csv
qecref compare certificates.csv mine=my_predictions.b8 other=other.b8 --actual obs_flips.b8
```

Files may be in any of Stim's result formats (`01`, `b8`, `r8`, `hits`, `dets`, `ptb64`) or `.npy`; the ending decides. Start with
`--shots 100`. An interrupted run goes on with `--resume`. `--effort quick` gives up early on hard shots.

Try it on the [data set](dataset/README.md), which needs no computing:

```sh
cd dataset/d7_at_q6_7_X_r10
qecref compare certificates.csv matching=predicted_pymatching.b8 libra=predicted_google_libra.b8 --actual obs_flips_actual.b8
```

In Python:

```python
from qecref import Reference, compare, wrong_shots

result = Reference("model.dem").certify(events)          # shots x detectors, 0/1
print(compare(result, my_predictions, actual_flips))
shots, sure = wrong_shots(result, my_predictions)        # where the decoder is proven not optimal, the worst first
```

### Columns of the certificates

| Column | Meaning |
|---|---|
| `shot` | row in the events file, from 0 |
| `status` | `certified`; `open`: no proof found, `decision` is only a good guess; `impossible`: no set of faults explains the events |
| `decision` | 1 if a flip of the observable is the more likely class |
| `p1_low`, `p1_high` | the probability of a flip, given the events and under the model, lies between these |
| `mass_0`, `mass_1` | weight of the faults that were summed, per class, relative to "no fault"; relative error below 1e-9 |
| `charge_0`, `charge_1` | upper bound on the weight that was left out |
| `stage`, `seconds` | effort that was needed |

A decision is certified if `mass` of its class exceeds `mass + charge` of the other.

### Reading a comparison

- *Expected failures* are what the model predicts for exactly these detection events. The first number is an estimate from the summed weights. The
  proven interval around it is wide, because the program stops working on a shot as soon as its decision is proven.
- *Avoidable* is the part that the most likely decisions would have saved.
- *Reference against the model* compares the failures seen with the estimate. Large positive values mean that the device is worse than the model.

### The fast decoder

`qecref decode model.dem events.b8 -o predictions.b8` runs the project's own decoder. It is close to the most likely decision, needs no training
data and gives no proof. `--setting main` is about twice as fast as the default `accurate`.

## What "certified" means, and what it does not

- **Relative to the model.** The decision is the most likely one for exactly the probabilities in your `.dem` file. A certified decision can
  still be the wrong one for the shot, and on a real device the model is never exact.
- **What the proof rests on.** The method, which sums the likely faults and bounds everything it drops, is proven in Lean 4 for exact arithmetic
  (`lean/QecCert/PrunedMass.lean`, theorem `plan_decision`). The C++ program that carries it out, with every operation rounded upwards, is tested
  against exact results, not proven, and no separate checker re-reads its output.
- **Decompositions are ignored.** The full mechanisms count, not their graphlike parts. A matching decoder is therefore compared with the full model.
- **One observable at a time** (`--observable`); the others are summed over.

## Limits

- Class weights below about 1e-250 (shots with very many detection events) are too close to the limits of the number format: such a shot stays
  `open`, with probability limits 0 and 1.
- At most 127 detectors open at the same time: surface codes with full circuit noise up to about distance 9.
- Effort grows fast with distance, length and noise. On Google's distance-7 chip data with 10 cycles about 97 % of the shots are certified, half of them
  within 1.5 seconds; with 30 cycles about 70 %, in minutes per shot.
- A shot that reaches the last stage at distance 7 needs one to several GB of memory. Use fewer `--jobs` or `--effort standard` if memory is short.

## Tests

`python -m pytest tests` compares with exact results: all fault sets of random small models in rational arithmetic, and an unpruned recursion for the
surface code, in both cases with settings so coarse that the bounds matter.

## Related work and license

Summing classes by a frontier recursion: Frontier ([arXiv:2606.20513](https://arxiv.org/abs/2606.20513)). Bounding a pruned sum by upper bounds on the pruned
parts: Viricel et al. (CP 2016), Lou et al. (AAAI 2017). Developed by Aziz F. Zambak together with Claude (Anthropic).
Code: Apache License 2.0. Data set: CC BY 4.0, derived from Google Quantum AI's data, see [its README](dataset/README.md).
