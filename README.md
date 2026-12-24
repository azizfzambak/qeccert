# QecCert

A checker for **individual shots** of a quantum error-correction decoder. The decoder and the certificate generator are not
trusted. A small checker, proven sound in Lean 4, verifies a certificate for each shot. All statements are relative to
the given integer-weighted detector error model.

| Verdict | What is proven |
|---|---|
| `correct Γ w c` | All lightest faults consistent with the syndrome lie in the predicted class; complementary gap ≥ Γ − w |
| `wrong w Λ c` | No lightest consistent fault lies in the predicted class |
| `radius Γ` | Every consistent fault lighter than Γ lies in the predicted class; nothing else is claimed |
| `rejected` | Some part of the certificate is invalid |

Numbers are in doubled weight units; `c` is the number of errors in the explicit fault of weight `w`. With it, the verdicts carry
over to the unrounded weights when `w + 2c < Γ` (for `wrong`: `w + 2c < Λ`), which is also proven. `correct` does **not** mean that the
logical outcome was right: the fault that occurred need not be a lightest one.

**Robust verdicts.** With two model files, a lower and an upper weight for every mechanism, one certificate shows that a decision is
the same for *all* real weights in between and for all their multiples (`correct`, `wrong`), or that some model in the range
contradicts it (`refutable`). Also proven in Lean, for the function that runs.

**Path verdicts.** With `--path=2` the second file is the other end of a path: `constant` means that the decision is right for every model
between the two, at any common scale; `refutable P Q` names a model in between where it is wrong. Also proven in Lean.

## Build

Needs [elan](https://github.com/leanprover/elan), a C++20 compiler and Python 3.11+.

```sh
make setup    # Python packages and prebuilt Mathlib
make          # proofs, checker, certificate generator
make test
make pm_duals # optional: certificates from PyMatching's own duals; fetches the sources of PyMatching 2.4.0 and Stim
```

`make setup` (its Mathlib cache download) and the workflow in `.github/` have not been run by us, because our build machine had no
access to the cache; there Mathlib was compiled from source.

All files are written with LF line ends and UTF-8 on every system, and the checker refuses CRLF with a message that says so. We tested this by
giving Python the Windows defaults on Linux, not on a Windows machine.

## Use

```sh
cd python
# d = 5 memory experiment: sample, decode with PyMatching, certify, check
python cli.py simulate -d 5 -p 0.003 -n 5000 --min-gap 3
# flip 5 % of the predictions on purpose: they are proven wrong
python cli.py simulate -d 5 -p 0.003 -n 2000 --break 0.05
# your own circuit and your own decoder's predictions (one line of 0/1 per shot)
python cli.py audit --circuit c.stim --dets events.01 --pred predictions.01
# published predictions of the 2022 Google data set (doi:10.5281/zenodo.6804040, unpacked in DATA)
python hardware.py DATA surface_code_bX_d5_r25_center_5_5 pymatching out.json
# Google's 2024 data (doi:10.5281/zenodo.13273331): every decoder against one certificate per shot, needs `make pm_duals`
python google2024.py DATA d7_at_q6_7/X/r30 rl_optimized 50000 out.json
# decisions that hold for every model between two error models of the same circuit
python robust.py out.json 1000 detection_events.b8 obs_flips_actual.b8 a.dem b.dem
# toric code and the [[72,12,6]] code with all their observables
python multi.py out.json bb72 1 0.03 200 1 20
# lower bound on the distance of the graphlike model
python distance.py distance.json 3 5 7
# the checker on its own
../lean/.lake/build/bin/qeccheck model.dem shots.txt cert.txt            # one model
../lean/.lake/build/bin/qeccheck lower.dem shots.txt cert.txt upper.dem  # a range of models
```

Three generators, none of them trusted: `certifier/certify.cpp` (own matching algorithm, one observable, matchable models),
`certifier/pm_duals.cpp` (reads PyMatching's duals, same models, much faster) and `python/hyper.py` (linear programming, any model with
hyperedges and several observables, not always tight).

## Reproduce the paper's numbers

```sh
scripts/reproduce.sh results DATA       # several hours; every experiment is one line in this script
scripts/reproduce_more.sh results DATA2 # about a day: 2024 data, ranges of models, other devices and codes; needs `make pm_duals`
python paper/tables.py && cd paper && pdflatex main && pdflatex main
```

`paper/tables.py` stops if a result contradicts a statement in the text such as "all bounds were tight".

## Files

- `docs/DEFINITIONS.md`: what the theorems say, line by line, for readers who do not know Lean. **Start here to judge the claims.**
- `lean/QecCert/Plain.lean`: the main theorems without matrices. `Spec.lean`, `Semantics.lean`: the matrix version.
- `lean/QecCert/Exec.lean`: the executable checker. `Refine.lean`, `Sound.lean`: refinement and soundness proofs.
- `lean/QecCert/Real.lean`, `Quantize.lean`: from integer weights to real weights.
- `lean/QecCert/RobustExec.lean`, `Robust.lean`: ranges of weights, executable part and proofs. `PathExec.lean`, `Path.lean`: paths of models.
- `lean/QecCert/Example.lean`: a worked example in the Lean kernel. `Audit.lean`: axiom and override audit, part of the build.
- `lean/Main.lean`, `Format.lean`, `Sha256.lean`: command line, parser, hash (trusted, not verified).
- `certifier/`: certificate generators in C++, untrusted.
- `docs/FORMAT.md`: file format with a complete example.
- `python/`: `pilot.py` (tightness, cost), `hardware.py`, `legacy_matching.py`, `faults.py` (faulty decoders), `independent.py` (integer
  programming, hyperedges), `fuzz.py`, `fuzz_ranges.py` (damaged files), `spec_check.py` (definitions), `kernel_diff.py` (kernel replay), `distance.py`,
  `google2024.py`, `postselect.py` (2024 data), `hardware2024.py`, `disputed.py`, `cross_check.py` (comparison with Fusion Blossom and between the generators), `nighthawk_extract.py`,
  `hardware_other.py` (IBM Nighthawk), `robust.py`, `radius.py`, `path.py`, `ibm_repetition.py` (ranges of models), `hyper.py`, `hyper_audit.py`, `colour_recheck.py`, `multi.py` (beyond
  matching), `pm_duals.py`, `collect.py`.
- `results/`: raw results. `paper/`: the paper and the script that builds its tables.

## Limits

Verdicts are relative to the given decomposed model. The tool is for offline auditing: a check costs many times a decoding. The
definitions have not been audited by an independent person. Related work, including an earlier Lean-verified checker for
minimum-weight certificates, is discussed in the paper.

This project was developed by Aziz F. Zambak together with Claude (Anthropic); see the disclosure in the paper.

## Paper

A. F. Zambak, *QecCert: machine-checked logical-class certificates for individual shots of matching decoders*, version 0.4.2, Zenodo (2026),
[doi:10.5281/zenodo.25614010](https://doi.org/10.5281/zenodo.25614010). The PDF is also in `paper/main.pdf`.

## License

Code: Apache License 2.0 (`LICENSE`). Paper (`paper/`): CC BY 4.0. The hardware data are not included.
