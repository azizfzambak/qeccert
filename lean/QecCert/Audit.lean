import QecCert.Example
import QecCert.Real
import QecCert.Plain
import QecCert.Robust
import QecCert.Path
import QecCert.BranchExample
import QecCert.Cone
import QecCert.ConeExample
import QecCert.FanoExample
import QecCert.LowerBound
import QecCert.Cells
import QecCert.Hybrid
import QecCert.ChainShort
import QecCert.Quantize
import QecCert.Format
import QecCert.Sha256

/-! # Axiom and override audit (threshold T4). The build fails if either check fails. -/

open Lean Elab Command

/-- Fail unless every listed theorem depends only on the three standard axioms. -/
elab "#audit_axioms " ns:ident+ : command => do
  for n in ns do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let ax ← liftCoreM <| collectAxioms c
    let bad := ax.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    if bad.isEmpty then logInfo m!"{c}: {ax.toList}"
    else throwError "{c} depends on {bad.toList}"

/-- Everything reachable from `c` through types and values. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | c :: cs =>
    if seen.contains c then closure env cs seen else
    match env.find? c with
    | none => closure env cs seen
    | some i => closure env (i.getUsedConstantsAsSet.toList ++ cs) (seen.insert c)

/-- Walk the dependency closure of the executable checker. Fail if a project definition in it is an
axiom, `unsafe`, `partial`, `extern` or `implemented_by`; list the overrides that Lean's own core
library brings in (native `Nat` and `Array`), which belong to the trusted compiler. -/
elab "#audit_overrides " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let all := (closure env [c] {}).toList
  let mut core : List Name := []
  let mut project : Nat := 0
  for d in all do
    let some i := env.find? d | continue
    let mine := (`QecCert).isPrefixOf d
    if mine then project := project + 1
    let over := i.isUnsafe || i.isPartial || (getExternAttrData? env d).isSome
      || (Compiler.getImplementedBy? env d).isSome || (i matches ConstantInfo.axiomInfo _)
    if over then
      if mine then throwError "override or axiom in {d}"
      core := d :: core
  logInfo m!"{c}: {all.length} constants, {project} from this project, none overridden. Core overrides: {core}"

#audit_axioms QecCert.weak_duality QecCert.shot_radius QecCert.wrong_decision
  QecCert.correct_sound QecCert.wrong_sound QecCert.radiusOnly_sound QecCert.correct_lightest
  QecCert.correct_gap QecCert.wrong_lightest QecCert.distance_sound QecCert.radius_transfer
  QecCert.correct_transfer QecCert.optimal_transfer QecCert.wrong_transfer
  QecCert.correct_real QecCert.correct_real_lightest QecCert.wrong_real QecCert.wrong_real_lightest
  QecCert.correct_real_doubled QecCert.wrong_real_doubled
  QecCert.Plain.correct QecCert.Plain.wrong QecCert.Plain.radius QecCert.Plain.exists_lightest QecCert.Plain.not_both
  QecCert.Plain.robust_correct_gap QecCert.Plain.robust_wrong_gap QecCert.Plain.robust_refutable_gap
  QecCert.Plain.robust_correct QecCert.Plain.robust_wrong QecCert.Plain.robust_refutable
  QecCert.Plain.robust_correct_gap_scaled QecCert.Plain.robust_refutable_within
  QecCert.Plain.rounded_iff_box QecCert.Plain.robust_single_correct QecCert.Plain.robust_single_wrong
  QecCert.Plain.path_constant QecCert.Plain.path_refutable
  QecCert.Plain.box_margin_exact QecCert.Plain.not_holdsOn_and_failsIn QecCert.Plain.robust_correct_holdsOn QecCert.Plain.robust_refutable_failsIn
  QecCert.Plain.holds_iff_lightest QecCert.Plain.failsIn_iff_not_holdsOn QecCert.Plain.path_constant_holdsOn QecCert.Plain.path_refutable_failsIn
  QecCert.Plain.branch_iff QecCert.Plain.branch_holdsOn QecCert.BranchExample.branches QecCert.BranchExample.no_single_witness
  QecCert.Farkas.alternative QecCert.Plain.cone_holds_iff QecCert.Plain.cone_fails_iff QecCert.Plain.box_fails_iff QecCert.Plain.cone_trichotomy
  QecCert.Plain.cell_cover_iff QecCert.Plain.cell_certificates_iff QecCert.Plain.margin_chain
  QecCert.ConeExample.mix_holds QecCert.ConeExample.middle_fails QecCert.ConeExample.pairwise_falls_behind QecCert.ConeExample.all_faults
  QecCert.FanoExample.two_leaves QecCert.FanoExample.no_single_leaf
  QecCert.LowerBound.branch_exponential QecCert.Plain.reroute_sound QecCert.Plain.hybrid_iff QecCert.Plain.hybrid_holdsOn
  QecCert.LowerBound.reroute_chain QecCert.LowerBound.exponential_gap
  QecCert.Example.distance_three QecCert.Example.verdictA' QecCert.Example.verdictB QecCert.Example.verdictC
#audit_overrides QecCert.verdictWith
#audit_overrides QecCert.robustVerdictWith
#audit_overrides QecCert.isBox
#audit_overrides QecCert.hybridVerdictWith
#audit_overrides QecCert.coneVerdictWith
#audit_overrides QecCert.coneRefutes
#audit_overrides QecCert.pathVerdictWith
#audit_overrides QecCert.sameShape
#audit_overrides QecCert.SDem.adj
#audit_overrides QecCert.branchVerdict
#audit_overrides QecCert.coneVerdictWith
#audit_overrides QecCert.coneRefutes
#audit_overrides QecCert.boxRefutes
