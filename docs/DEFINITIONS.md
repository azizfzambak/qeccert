# The definitions, line by line

A Lean proof guarantees that a theorem follows from the definitions. It does not guarantee that the definitions say what we
mean. This page explains every definition that the main theorems depend on, for a reader who does not know Lean. No independent
expert has examined them so far; the last section lists what was done instead.

## Shortest route: `Plain.lean`

The main theorems are proven a second time in elementary terms. To judge whether they say the right thing it is enough to
read these five definitions and three statements. No matrices and nothing from `Spec.lean` are needed.

| Lean | In words |
|---|---|
| `D.m`, `D.k`, `D.cols` | number of detectors, number of observables, list of mechanisms. Rows `0 … m-1` are detectors, rows `m … m+k-1` observables |
| `(D.col j).rows`, `(D.col j).w` | the rows that mechanism `j` flips; its stored weight |
| `touching D F r := #{j ∈ F \| r ∈ (D.col j).rows}` | how many mechanisms of the set `F` flip row `r` |
| `Explains D fired F` | every number in `F` is a mechanism, and for every detector `d`: `d` is in the fired list exactly when an odd number of mechanisms of `F` flip it |
| `Agrees D pred F` | for every observable `i`: `i` is in the predicted list exactly when an odd number of mechanisms of `F` flip row `m + i` |
| `cost D F := ∑ j ∈ F, (D.col j).w` | the sum of the weights |
| `Lightest D fired F` | `F` explains the syndrome, and no set that explains it costs less |

`D.wf = true` is a condition the program tests when it reads the model: there is at least one observable, and the rows of each
mechanism are listed in increasing order without repeats and exist.

**`Plain.correct`.** If the checker answers `correct Γ w size flag`, then

1. some set `F` explains the syndrome, agrees with the prediction, costs `w` and has `size` mechanisms, and if the flag is set,
   `F` is a lightest set;
2. `w < Γ`;
3. every set that explains the syndrome and does not agree with the prediction costs at least `Γ`;
4. every lightest set agrees with the prediction.

**`Plain.wrong`.** If it answers `wrong w Λ size`, then

1. some set explains the syndrome, does not agree with the prediction, costs `w` and has `size` mechanisms;
2. `w < Λ`;
3. every set that explains the syndrome and agrees with the prediction costs at least `Λ`;
4. no lightest set agrees with the prediction.

**`Plain.radius`.** If it answers `radius Γ`, every set that explains the syndrome and costs less than `Γ` agrees with the
prediction.

Two further theorems show that the statements are not empty: if any set explains the syndrome, a lightest one exists
(`exists_lightest`), and the same prediction for the same shot can never be called `correct` with one certificate and `wrong`
with another (`not_both`).

What the statements do **not** say: that the lightest fault is the one that happened; that the lightest class is the most
probable one; that the model describes the device.

## Robust verdicts: `RobustExec.lean` and `Robust.lean`

Here the weights are not given but only bounded: two models `lo` and `hi` list the same mechanisms with a lower and an upper weight.

| Lean | In words |
|---|---|
| `ucost u F := ∑ j ∈ F, u j` | the cost of the set `F` for weights `u` (real numbers, or any linearly ordered field) |
| `InBox lo hi δ u` | `δ · lo.w j ≤ u j ≤ δ · hi.w j` for every mechanism `j`; `δ` is the value of one stored unit |
| `LightestFor D fired u F` | `F` explains the syndrome, and no set that explains it costs less for the weights `u` |
| `isBox lo hi` | tested by the program: same rows for every mechanism, no lower weight above its upper weight |
| `corner lo hi W` | the model with the weights of `hi` on the mechanisms in `W` and those of `lo` on all others |

**`Plain.corner_gap`.** For a set `W`, any set `G` and any weights `u` in the box, the cost of `G` minus the cost of `W` is at least
what it is in `corner lo hi W`. The mechanisms that `G` and `W` share cancel; those only in `W` cost most there and those only in
`G` cost least. So one certificate, for one integer model, speaks for the whole box.

**`Plain.robust_correct`.** If the checker answers `correct gap`, then for all weights `u` of which some positive multiple `a · u` lies in the
box, every lightest set for `u` agrees with the prediction.

**`Plain.robust_wrong`.** If it answers `wrong gap`, then for all such `u` no lightest set for `u` agrees with the prediction.

**`Plain.robust_refutable`.** If it answers `refutable gap`, there are weights in the box for which no lightest set agrees with the
prediction. The box is the one of stored integers. When these were rounded outward, it can stick out of the intervals that were meant.

**`Plain.robust_refutable_within`.** Let `a j ≤ b j` be the intervals before rounding, and let the stored box stick out of them by at most `e`
units at each end. If `gap` exceeds `e` times the number of mechanisms, there are weights `v` with `a j ≤ v j ≤ b j` for which no
lightest set agrees with the prediction. The scripts count a refutation only under this condition.

**Why the multiple `a` is allowed.** Multiplying all weights by one positive number changes neither which set is the
lightest nor its class (`Plain.lightest_scale`). Two models may therefore be put on a common scale before the box between them is
formed. A gap bound for `u` itself is the one of the box divided by `a` (`Plain.robust_correct_gap_scaled`). The factor is chosen by a script and is not trusted: whatever factor was used, the theorem covers both models as long
as each lies in the box after multiplication, and the box is built from the scaled models. Gaps are measured on the scale of the box.

**Special cases.** `Rounded D δ e u` says that `u` exceeds the stored weights of `D` by at most `e` units per mechanism. By
`rounded_iff_box` this is the box between `D` and `widen D e`, so rounding is a case of the same theorem. With `lo = hi`, `correct` and
`wrong` are the ordinary verdicts with the same margins (`robust_single_correct`, `robust_single_wrong`).

`undecided` claims nothing. It can occur although one class is lightest in the whole box, because the certificate
speaks for one fault `W`, while different members of the box may have different lightest faults.

## Verdicts along a path of models: `PathExec.lean` and `Path.lean`

Two models `A` and `B` with the same mechanisms (`sameShape A B`, tested by the program) and their unrounded weights `u` and `v`, with
`Rounded A δ e u` and `Rounded B δ e v`.

| Lean | In words |
|---|---|
| `comb A B p q` | the integer model with weights `p · A.w j + q · B.w j` |
| `mix a b u v` | the weights `a · u j + b · v j` |
| `Beats A fired pred u F` | `F` explains the syndrome, agrees with the prediction, and costs less for `u` than every explanation that disagrees |

**`Plain.path_constant`.** If the checker answers `constant`, then for all `a, b ≥ 0` that are not both zero, every lightest set for
`mix a b u v` agrees with the prediction. This covers the segment between `u` and `v` and all multiples of its points.

**`Plain.path_refutable`.** If it answers `refutable p q`, then `p + q > 0` and no lightest set for `mix p q u v` agrees with the prediction.

The step from finitely many tests to all `a, b` is `Beats.mix`: a set that beats all others for `u` and for `v` does so for every combination.

**Not covered by any of these statements:** models with other mechanisms or other detectors, and the question whether the family that was
supplied contains the device.

## The matrix version: `Spec.lean` and `Semantics.lean`

| Lean | In words |
|---|---|
| `DEM m n k` with `H`, `L`, `w` | an `m × n` and a `k × n` matrix over the integers modulo 2, and `n` natural numbers. `H i j = 1`: mechanism `j` flips detector `i`. `L i j = 1`: it flips observable `i` |
| `e : Fin n → ZMod 2` | a fault: for each mechanism 0 or 1 |
| `weight w e := ∑ j, if e j = 1 then w j else 0` | sum of the weights of the mechanisms in `e` |
| `faults e` | the number of mechanisms in `e` |
| `Consistent D s e := D.H *ᵥ e = s` | matrix times vector modulo 2: `e` produces the syndrome `s` |
| `D.L *ᵥ e` | the class of `e`: which observables it flips |
| `IsLightest D s e` | `e` is consistent, and every consistent `f` weighs at least as much |
| `IsRadius D s lhat Γ` | every consistent `f` that weighs less than `Γ` has class `lhat` |
| `Packing`, `value`, `load`, `Feasible` | Definition 1 of the paper. They occur in proofs, not in the statements about the program |
| `cnt l r := (l.count r : ZMod 2)` | how often `r` occurs in the list `l`, modulo 2 |
| `D.toDEM` | the matrices written down by the file: `H i j` is `cnt` of row `i`, and `L i j` of row `m + i`, in the row list of mechanism `j` |
| `vec n l` | the 0/1 vector of length `n` with 1 at the positions listed in `l` |

`Real.lean` adds `rweight u e`, the weight for true weights `u`, and `RoundsDown w u δ ε`: `δ > 0` and
`δ · w j ≤ u j ≤ δ · w j + ε` for every `j`. That the stored weights satisfy this is the one assumption about real numbers.
The file format stores `2 ⌊u / step⌋`, so `δ = step / 2` and `ε = step`.

## What supports this reading, short of an expert audit

* The matrix version and the elementary version were written differently, and Lean proves that the first implies the second.
* `python/spec_check.py` lets Lean evaluate both versions of the definitions on every fault of random small models, with
  hyperedges and two observables, and compares syndrome, class, weight and size with a separate Python enumeration.
* The verdicts are compared with brute force, with an integer programming solver, and with a second matching reduction.
* The worked example of `Example.lean` can be followed by hand.

These checks were designed and run by the same AI system that wrote the definitions. They reduce the risk of a slip. They do not
replace an independent reader. Anyone who can read the tables above can check them against the two short Lean files; reports of
discrepancies are welcome.

## Decision regions and branch certificates: `Regions.lean` and `Branch.lean`

- `Holds D fired pred u`: for the weights `u`, some margin `v > 0` exists such that every explanation outside the predicted class is
  heavier by `v` than some explanation inside. `holds_iff_lightest`: the same as "every lightest explanation is in the class".
- `HoldsOn … U`, `FailsIn … U`: holds for every member of `U`; some member has a lightest explanation outside the class. Exactly one of
  the two is true (`failsIn_iff_not_holdsOn`). A tie counts as failing.
- `box_margin_exact`: the margin over a box can be computed fault by fault: `F` outside against `W` inside is worth `cornerVal`, the lower
  weights of `F` without `W` minus the upper weights of `W` without `F`.
- `branch_iff`: **soundness and completeness.** For `gap > 0`, a tree with that gap is accepted by `branchVerdict` if and only if the margin
  is at least `gap` everywhere in the box. It says nothing about the size of the tree.
- `BranchExample.lean`: a box with six mechanisms in which the decision holds, two leaves prove it, and no single fault does.

## Sets of models: `Cone.lean`

- `genSet`: all real combinations `∑ c g` with `c ≥ 0` and `c g > 0` for some point `g`. It contains every positive multiple of its members,
  which changes no decision. By the theorem of Minkowski and Weyl every rational polyhedron of nonnegative weights is of this form up to
  such multiples; that step is not formalised.
- `cone_holds_iff`: the decision holds on the whole set if and only if `coneVerdict` accepts some tree.
- `FailsStrictlyIn`: at some member an explanation outside the class is lighter than all inside. `cone_fails_iff`: this is so if and only if
  `coneRefutes` accepts some refutation; the refuting model can always be taken with whole coefficients. `box_fails_iff`: the same for a box.
- `cone_trichotomy`: the decision holds on the set, or fails strictly in it, or the best that the outside achieves is an exact tie. Only the
  tie has no certificate of either kind.
- `cell_cover_iff`: `polytope V` is the convex hull of the rational points `V`, for weights in any ordered field. If the predicted class explains
  the shot, the decision holds on it exactly when it is the union of finitely many such polytopes, each with one fault of the class that wins at
  all listed points by at least some rational `η > 0`.
- `cell_certificates_iff`: the same with accepted certificates. `VertexCert` says that `q * v` is whole, that the checker accepts the tree for the
  box that contains only this model, with margin 1, and that the named fault is the witness at every leaf.
- `margin_chain`: best single witness, one witness per competitor, true margin, in this order.
- `LowerBound.branch_exponential`: for every `k` a box with `2 k + 2` mechanisms and one fired detector, in which the decision holds with
  margin 4 and every accepted tree has at least `2 ^ k` leaves.
- `FanoExample.no_single_leaf`: a fixed model with hyperedges in which a tree with two leaves proves the decision and no tree with one leaf is accepted,
  whatever its witness, packing and gap, and by whatever factor the weights are multiplied.
- `ConeExample.pairwise_falls_behind`: on a segment of models one witness per competitor is worth -2, the true margin is 1.

## Rerouting leaves: `Hybrid.lean` and `ChainShort.lean`

- `reroute_sound`: if `checkReroute` accepts, every fault outside the class that uses all of `A` and none of `R` is beaten by `gap` at its own corner by some
  fault of the class. The certificate does not name that fault; it is the outside fault with its way to the wrong boundary exchanged for a known path.
- `hybrid_iff`: a tree with leaves of both kinds is accepted for some certificate exactly when the margin is at least `gap` in the box; `hybrid_holdsOn`
  is the statement for users.
- `exponential_gap`: on the family of `branch_exponential`, trees without rerouting need `2 ^ k` leaves; one rerouting leaf is enough.
- Not in Lean: that one rerouting leaf always exists if one detector has fired and the decision holds. The paper proves it, and it was tested.
