# Interchange format, version 1

Three text files, LF line ends, single spaces, decimal numbers of at most 18 digits without leading zeros. Every file
ends with a line `end`. `LIST` means `len x1 … x_len`. Anything else is refused.

**Rows** are numbered `0 … m-1` (detectors) and `m … m+k-1` (observables). **Mechanisms** are numbered from 0 in file
order. **Weights are stored doubled**, so that half-integral packings stay integral.

## Error model

```
qecdem 1
dims m n k
e WEIGHT LIST(detectors) LIST(observables)      n lines; both lists strictly increasing
end
```

## Shots

```
qecshots 1
s LIST(fired detectors) LIST(observables predicted to flip)
end
```

## Certificate

```
qeccert 1
dem SHA256(error-model file)
shots SHA256(shots file)
upper SHA256(second model file)     only for robust verdicts, see below; with --path=E: path E SHA256(second model file)
twist ROW LIST(detectors)           optional
shot 0
w LIST(mechanisms)                  the decoder's correction, strictly increasing
c LIST(mechanisms)                  a lighter fault in another class
h PACKING                           on the syndrome-only system
a PACKING                           on the same-class system
o PACKING                           on the opposite-bit system, one line per observable, in order
shot 1
…
end
```

All parts of a shot are optional. If a part is present and invalid, the shot is `rejected`.

```
PACKING := P count (y LIST(rows))*                                     plain list
         | [C count (y LIST(rows))*] [T count (arity y LIST(rows))*]   chain, then tree
```

* **P**: every item lists its whole row set.
* **C**, a chain: the row set of link `i` is the sum modulo 2 of the lists of links `0 … i`. Meant for one long nested
  sequence; it is checked in a single sweep.
* **T**, a tree in postfix order: the row set of an item is the sum modulo 2 of its own rows and of the sets of the last
  `arity` items that no later item has used.

Capacities are shared by all items of a packing, chain and tree together. In the `C` and `T` forms, a link or item that
lists an observable row with a twist also gets the rows of that twist (boundary splitting). The expansion of twists is not
trusted; the expanded rows are what is checked.

**What "sum modulo 2" means.** Row sets are vectors over the two-element field. If a row occurs twice, in an item's own list
or in two children, it cancels. Neither format requires sets to be disjoint or nested; the generator happens to produce
disjoint own lists. The parity of an item is the parity of its resulting row set against the right-hand side, and its support
is the set of mechanisms that touch the row set an odd number of times. Both are recomputed by the checker.

## A complete example

Two shots of the d = 3 code-capacity model used in `lean/QecCert/Example.lean` (four detectors, one observable, unit weights
stored as 2): in the first, detectors 0 and 1 fired, in the second none; "not flipped" is predicted for both.

```
qecdem 1                 qecshots 1          qeccert 1
dims 4 9 1               s 2 0 1 0           dem <sha256 of the model file>
e 2 1 0 1 0              s 0 0               shots <sha256 of the shots file>
e 2 1 0 1 0              end                 shot 0
e 2 1 2 1 0                                  w 1 4
e 2 2 0 3 0                                  h P 1 2 1 0
e 2 2 0 1 0                                  o P 2 2 1 4 2 1 1
e 2 2 1 2 0                                  shot 1
e 2 1 3 0                                    w 0
e 2 1 1 0                                    o C 3 2 1 4 2 2 0 2 2 2 1 3
e 2 1 1 0                                    end
end
```

`w`: the correction is mechanism 4. `h`: one item, multiplicity 2, row set {0}; no consistent fault weighs less than 2.
`o`: two items with row sets {4} (the observable) and {1}, multiplicity 2 each; no consistent fault of the other class weighs less
than 4. The output is `0 correct 4 2 1 optimal`. The second shot is the distance certificate: a chain with row sets {4},
{0, 2, 4} and {0, 1, 2, 3, 4}. The output is `1 correct 6 0 0 -`: every undetected fault that flips the observable weighs at
least 6, that is, has at least three errors.

## Robust verdicts: two model files

`qeccheck LOWER.dem SHOTS CERT UPPER.dem` reads a box of models: the weight of every mechanism may lie anywhere between its
weight in the first and in the second file. Both files must list the same mechanisms in the same order, with no lower weight
above its upper weight, and the certificate must contain the `upper` line. The rest of the format is unchanged. The checker
chooses the model of the box against which a certificate is checked:

* no `c` part: the model with upper weights on the mechanisms of `w` and lower weights elsewhere, the worst one for `w`;
* with a `c` part: first the worst model for `c` (then the prediction is wrong in the whole box), then the best one, with lower
  weights on `c` and upper weights elsewhere (then it is wrong in at least one model).

```
INDEX correct GAP       in every model of the box all lightest faults are in the predicted class, by at least GAP
INDEX wrong GAP         in every model of the box no lightest fault is in the predicted class
INDEX refutable GAP     in some model of the box no lightest fault is in the predicted class
INDEX undecided         the certificate is valid and shows none of the above
INDEX rejected
```

GAP is in stored units and refers to weightings in the box, real ones included. When the files are written, lower weights are rounded
down and upper ones up. So `correct` and `wrong` hold for the unrounded intervals without a further condition. `refutable` names a model
in the stored box, which can be slightly larger than the unrounded one. If it sticks out by at most E units at each end, GAP > E * (number of
mechanisms) guarantees a refuting model within the unrounded intervals (`robust_refutable_within`); the scripts in `python/` require this.

## Verdicts along a path: `--path=E`

`qeccheck A.dem SHOTS CERT B.dem --path=E` is about all models `a * A + b * B` with `a, b >= 0`. Both files must list the same mechanisms
in the same order. `E` bounds how many units the stored weights may lie below the true ones; for files written by `qectool.py` it is 2.
The fourth line of the certificate is `path E SHA256(B.dem)`. The parts of a shot are either empty, or a tree in postfix order:

```
w LIST(mechanisms)      a new leaf: a fault in the predicted class
l PACKING               on the opposite-bit system for the left end of its segment, one line per observable
r PACKING               the same for the right end
s                       joins the last two trees at the middle of their segment
```

or a refutation, `at P Q` followed by the parts of an ordinary certificate for the model `P * A + Q * B`. The whole path is the segment
from `(1, 0)` to `(0, 1)`; the middle of `(p, q)` and `(p', q')` is `(p + p', q + q')`. Ends are not written into the file.

```
INDEX constant          for every model of the path all lightest faults are in the predicted class
INDEX refutable P Q     for P * A + Q * B no lightest fault is in the predicted class
INDEX undecided         no certificate
INDEX rejected
```

## Output and exit codes

```
INDEX correct Γ w SIZE optimal|-      SIZE: number of mechanisms of the explicit fault with weight w
INDEX wrong w Λ SIZE                  SIZE: number of mechanisms of the lighter fault with weight w
INDEX radius Γ
INDEX rejected [reason]
```

followed by lines starting with `#`. With `--time` every verdict line ends with two numbers in nanoseconds: the time in the
verified function and the time for the whole shot (reading its lines, parsing, checking).

If the stored weights are `2 ⌊u / step⌋` for true weights `u`, a `correct` verdict carries over to the true weights when
`w + 2 SIZE < Γ`, with a gap of at least `(Γ - w - 2 SIZE) / 2 · step`; `wrong` carries over when `w + 2 SIZE < Λ`
(theorems `correct_real_doubled` and `wrong_real_doubled`).

Exit code 0: nothing rejected; 1: some shot rejected; 2: a file is malformed or a hash does not match. With exit code 2,
verdicts already printed must be discarded.

The hashes prevent mix-ups of files. They are no protection against a dishonest supplier, who can compute them too; the
protection against wrong certificates is the check itself, and the model and the predictions must come from a trusted place.
