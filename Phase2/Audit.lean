module

import Lean
import all TargetLattice
import all TargetCharacters
import all TargetOrder
import all TargetPoints
import all TargetQuotient
import all TargetDeck
import all TargetBaseChange
import all TargetGeneric
import all TargetTwist
import all TargetCurve
import all TargetCentralizer
import all TargetGeometric
import all TargetNormalized
import all TargetLocal
import all TargetAxis
import all TargetBranch
import all TargetOrdinaryAt
import all TargetChange
import all TargetResult
import all TargetCharts
import all TargetJoint
import all PhaseTwo
import all TargetLetter
import all TargetAnchor
import all TargetPsiLetter
import all TargetDirection

/-! Selected definitions for human review. -/
#print Liu1912.Target.Centralizer
#print Liu1912.Target.Centralizer.inducedByInner
#print Liu1912.Target.Centralizer.Normalization
#print Liu1912.Target.ByLabel
#print Liu1912.Target.Character
#print Liu1912.Target.unitTest
#print Liu1912.Target.Dominates
#print Liu1912.Target.Centralizer.neutral
#print Liu1912.Target.Centralizer.Q
#print Liu1912.Cartan.Based.Xmin.labelled
#print Liu1912.Cartan.Based.Xmin.OrdinaryTarget
#print Liu1912.Cartan.Based.Xmin.BranchTarget
#print Liu1912.Cartan.Based.Xmin.OrdinaryMatch
#print Liu1912.Cartan.Based.Xmin.RamifiedMatch
#print Liu1912.Cartan.Based.Xmin.Joint
#print Liu1912.Target.BasisAxis
#print Liu1912.Cartan.Based.Xmin.SendsOne
#print Liu1912.Cartan.Based.Xmin.imageOf

#check Liu1912.Cartan.Based.Xmin.integral_surjective
#print axioms Liu1912.Cartan.Based.Xmin.integral_surjective

#check Liu1912.Cartan.Based.Xmin.rootCharacter
#print axioms Liu1912.Cartan.Based.Xmin.rootCharacter

#check Liu1912.Cartan.Based.Xmin.rootCharacter_eval
#print axioms Liu1912.Cartan.Based.Xmin.rootCharacter_eval

#check Liu1912.Cartan.Based.Xmin.rootCharacter_bijective
#print axioms Liu1912.Cartan.Based.Xmin.rootCharacter_bijective

#check Liu1912.Cartan.Based.Xmin.rootCharacters
#print axioms Liu1912.Cartan.Based.Xmin.rootCharacters

#check Liu1912.Cartan.Based.Xmin.character_pairing
#print axioms Liu1912.Cartan.Based.Xmin.character_pairing

#check Liu1912.Cartan.Based.Xmin.orderVector
#print axioms Liu1912.Cartan.Based.Xmin.orderVector

#check Liu1912.Cartan.Based.Xmin.orderVector_rep
#print axioms Liu1912.Cartan.Based.Xmin.orderVector_rep

#check Liu1912.Cartan.Based.Xmin.orderVector_onto
#print axioms Liu1912.Cartan.Based.Xmin.orderVector_onto

#check Liu1912.Cartan.Based.Xmin.orderVector_kernel
#print axioms Liu1912.Cartan.Based.Xmin.orderVector_kernel

#check Liu1912.Cartan.Based.Xmin.ordinaryQuotient
#print axioms Liu1912.Cartan.Based.Xmin.ordinaryQuotient

#check Liu1912.Cartan.Based.Xmin.ordinaryQuotient_order
#print axioms Liu1912.Cartan.Based.Xmin.ordinaryQuotient_order

#check Liu1912.Cartan.Based.Xmin.ordinaryQuotient_psi
#print axioms Liu1912.Cartan.Based.Xmin.ordinaryQuotient_psi

#check Liu1912.Cartan.Based.Xmin.ordinaryQuotient_letter
#print axioms Liu1912.Cartan.Based.Xmin.ordinaryQuotient_letter

#check Liu1912.Target.Character
#print axioms Liu1912.Target.Character

#check Liu1912.Target.power
#print axioms Liu1912.Target.power

#check Liu1912.Target.power_generator
#print axioms Liu1912.Target.power_generator

#check Liu1912.Target.power_bijective
#print axioms Liu1912.Target.power_bijective

#check Liu1912.Target.extendSplitAlg
#print axioms Liu1912.Target.extendSplitAlg

#check Liu1912.Target.extendSplitAlg_single
#print axioms Liu1912.Target.extendSplitAlg_single

#check Liu1912.Target.groupLike_extend
#print axioms Liu1912.Target.groupLike_extend

#check Liu1912.Target.extendSplit
#print axioms Liu1912.Target.extendSplit

#check Liu1912.Target.all_characters
#print axioms Liu1912.Target.all_characters

#check Liu1912.Target.extendPoint
#print axioms Liu1912.Target.extendPoint

#check Liu1912.Target.character_value
#print axioms Liu1912.Target.character_value

#check Liu1912.Target.unitTest
#print axioms Liu1912.Target.unitTest

#check Liu1912.Target.discMap
#print axioms Liu1912.Target.discMap

#check Liu1912.Target.Dominates
#print axioms Liu1912.Target.Dominates

#check Liu1912.Target.exists_dominating
#print axioms Liu1912.Target.exists_dominating

#check Liu1912.Target.disc_test
#print axioms Liu1912.Target.disc_test

#check Liu1912.Target.zero_order
#print axioms Liu1912.Target.zero_order

#check Liu1912.Target.GeometricUnit
#print axioms Liu1912.Target.GeometricUnit

#check Liu1912.Target.monomial_ne_zero
#print axioms Liu1912.Target.monomial_ne_zero

#check Liu1912.Target.geometric_unit_iff
#print axioms Liu1912.Target.geometric_unit_iff

#check Liu1912.Target.Points
#print axioms Liu1912.Target.Points

#check Liu1912.Target.points
#print axioms Liu1912.Target.points

#check Liu1912.Target.extendPoint_pure
#print axioms Liu1912.Target.extendPoint_pure

#check Liu1912.Target.extendPoint_mul
#print axioms Liu1912.Target.extendPoint_mul

#check Liu1912.Target.groupLike_product
#print axioms Liu1912.Target.groupLike_product

#check Liu1912.Target.ramified
#print axioms Liu1912.Target.ramified

#check Liu1912.Target.read
#print axioms Liu1912.Target.read

#check Liu1912.Target.writePoint
#print axioms Liu1912.Target.writePoint

#check Liu1912.Target.write_value
#print axioms Liu1912.Target.write_value

#check Liu1912.Target.ordinary
#print axioms Liu1912.Target.ordinary

#check Liu1912.Target.ordinary_value
#print axioms Liu1912.Target.ordinary_value

#check Liu1912.Target.Preserves
#print axioms Liu1912.Target.Preserves

#check Liu1912.Target.evaluateGeometric
#print axioms Liu1912.Target.evaluateGeometric

#check Liu1912.Target.evaluateGeometric_add
#print axioms Liu1912.Target.evaluateGeometric_add

#check Liu1912.Target.evaluateGeometric_zero
#print axioms Liu1912.Target.evaluateGeometric_zero

#check Liu1912.Target.unitSubgroup
#print axioms Liu1912.Target.unitSubgroup

#check Liu1912.Target.directUnits
#print axioms Liu1912.Target.directUnits

#check Liu1912.Target.splitPoint
#print axioms Liu1912.Target.splitPoint

#check Liu1912.Target.splitPoint_eq
#print axioms Liu1912.Target.splitPoint_eq

#check Liu1912.Target.splitPoint_add
#print axioms Liu1912.Target.splitPoint_add

#check Liu1912.Target.ramifiedUnits
#print axioms Liu1912.Target.ramifiedUnits

#check Liu1912.Target.ramified_condition
#print axioms Liu1912.Target.ramified_condition

#check Liu1912.Target.ramified_model
#print axioms Liu1912.Target.ramified_model

#check Liu1912.Target.split_unit_test
#print axioms Liu1912.Target.split_unit_test

#check Liu1912.Target.ramified_integral
#print axioms Liu1912.Target.ramified_integral

#check Liu1912.Target.ramifiedQ
#print axioms Liu1912.Target.ramifiedQ

#check Liu1912.Target.ramifiedQ_mk
#print axioms Liu1912.Target.ramifiedQ_mk

#check Liu1912.Target.units
#print axioms Liu1912.Target.units

#check Liu1912.Target.ordinary_integral
#print axioms Liu1912.Target.ordinary_integral

#check Liu1912.Target.ordinary_image
#print axioms Liu1912.Target.ordinary_image

#check Liu1912.Target.ordinaryQ
#print axioms Liu1912.Target.ordinaryQ

#check Liu1912.Target.ordinaryQ_mk
#print axioms Liu1912.Target.ordinaryQ_mk

#check Liu1912.Target.axis
#print axioms Liu1912.Target.axis

#check Liu1912.Target.axis_mon
#print axioms Liu1912.Target.axis_mon

#check Liu1912.Target.reindex
#print axioms Liu1912.Target.reindex

#check Liu1912.Target.reindex_mon
#print axioms Liu1912.Target.reindex_mon

#check Liu1912.Target.transition
#print axioms Liu1912.Target.transition

#check Liu1912.Target.nest
#print axioms Liu1912.Target.nest

#check Liu1912.Target.nest_pure
#print axioms Liu1912.Target.nest_pure

#check Liu1912.Target.viaTower
#print axioms Liu1912.Target.viaTower

#check Liu1912.Target.specialize
#print axioms Liu1912.Target.specialize

#check Liu1912.Target.specialize_mon
#print axioms Liu1912.Target.specialize_mon

#check Liu1912.Target.specialize_pull
#print axioms Liu1912.Target.specialize_pull

#check Liu1912.Target.atLabel
#print axioms Liu1912.Target.atLabel

#check Liu1912.Target.change_coefficients
#print axioms Liu1912.Target.change_coefficients

#check Liu1912.Target.axis_specialize
#print axioms Liu1912.Target.axis_specialize

#check Liu1912.Target.axis_compare
#print axioms Liu1912.Target.axis_compare

#check Liu1912.Target.twist_specialization
#print axioms Liu1912.Target.twist_specialization

#check Liu1912.Target.branchSplit
#print axioms Liu1912.Target.branchSplit

#check Liu1912.Target.branch_action
#print axioms Liu1912.Target.branch_action

#check Liu1912.Target.ByLabel
#print axioms Liu1912.Target.ByLabel

#check Liu1912.Target.atLabel_move
#print axioms Liu1912.Target.atLabel_move

#check Liu1912.Target.by_label_move
#print axioms Liu1912.Target.by_label_move

#check Liu1912.Target.one_axis
#print axioms Liu1912.Target.one_axis

#check Liu1912.Target.curve_action
#print axioms Liu1912.Target.curve_action

#check Liu1912.Target.GroupAt
#print axioms Liu1912.Target.GroupAt

#check Liu1912.Target.groupOver
#print axioms Liu1912.Target.groupOver

#check Liu1912.Target.ambient
#print axioms Liu1912.Target.ambient

#check Liu1912.Target.ambient_mul
#print axioms Liu1912.Target.ambient_mul

#check Liu1912.Target.Centralizer
#print axioms Liu1912.Target.Centralizer

#check Liu1912.Target.Centralizer.stabilizer
#print axioms Liu1912.Target.Centralizer.stabilizer

#check Liu1912.Target.Centralizer.membership
#print axioms Liu1912.Target.Centralizer.membership

#check Liu1912.Target.Centralizer.includePoint
#print axioms Liu1912.Target.Centralizer.includePoint

#check Liu1912.Target.Centralizer.liftPoint
#print axioms Liu1912.Target.Centralizer.liftPoint

#check Liu1912.Target.Centralizer.rational
#print axioms Liu1912.Target.Centralizer.rational

#check Liu1912.Target.Centralizer.rational_apply
#print axioms Liu1912.Target.Centralizer.rational_apply

#check Liu1912.Target.extend_twice
#print axioms Liu1912.Target.extend_twice

#check Liu1912.Target.unitTest_extend
#print axioms Liu1912.Target.unitTest_extend

#check Liu1912.Target.ramified_direct
#print axioms Liu1912.Target.ramified_direct

#check Liu1912.Target.common_closure
#print axioms Liu1912.Target.common_closure

#check Liu1912.Target.Centralizer.inducedByInner
#print axioms Liu1912.Target.Centralizer.inducedByInner

#check Liu1912.Target.Centralizer.Normalization
#print axioms Liu1912.Target.Centralizer.Normalization

#check Liu1912.Target.Centralizer.Normalization.split
#print axioms Liu1912.Target.Centralizer.Normalization.split

#check Liu1912.Target.Centralizer.Normalization.inner
#print axioms Liu1912.Target.Centralizer.Normalization.inner

#check Liu1912.Target.Centralizer.Normalization.rigid
#print axioms Liu1912.Target.Centralizer.Normalization.rigid

#check Liu1912.Target.Centralizer.Local
#print axioms Liu1912.Target.Centralizer.Local

#check Liu1912.Target.Centralizer.neutral
#print axioms Liu1912.Target.Centralizer.neutral

#check Liu1912.Target.Centralizer.neutral_iff
#print axioms Liu1912.Target.Centralizer.neutral_iff

#check Liu1912.Target.Centralizer.geometricPoint
#print axioms Liu1912.Target.Centralizer.geometricPoint

#check Liu1912.Target.Centralizer.geometricPoint_value
#print axioms Liu1912.Target.Centralizer.geometricPoint_value

#check Liu1912.Target.Centralizer.neutral_generic
#print axioms Liu1912.Target.Centralizer.neutral_generic

#check Liu1912.Target.Centralizer.normal
#print axioms Liu1912.Target.Centralizer.normal

#check Liu1912.Target.Centralizer.Q
#print axioms Liu1912.Target.Centralizer.Q

#check Liu1912.Target.Centralizer.classOf
#print axioms Liu1912.Target.Centralizer.classOf

#check Liu1912.Target.Centralizer.compare
#print axioms Liu1912.Target.Centralizer.compare

#check Liu1912.Target.Centralizer.compare_class
#print axioms Liu1912.Target.Centralizer.compare_class

#check Liu1912.Target.atUnit
#print axioms Liu1912.Target.atUnit

#check Liu1912.Target.atUnit_mon
#print axioms Liu1912.Target.atUnit_mon

#check Liu1912.Target.cocharacter
#print axioms Liu1912.Target.cocharacter

#check Liu1912.Target.cocharacter_value
#print axioms Liu1912.Target.cocharacter_value

#check Liu1912.Target.reindex_value
#print axioms Liu1912.Target.reindex_value

#check Liu1912.Cartan.Based.Xmin.ordinaryOrders
#print axioms Liu1912.Cartan.Based.Xmin.ordinaryOrders

#check Liu1912.Cartan.Based.Xmin.read_order
#print axioms Liu1912.Cartan.Based.Xmin.read_order

#check Liu1912.Cartan.Based.Xmin.axis_order
#print axioms Liu1912.Cartan.Based.Xmin.axis_order

#check Liu1912.Cartan.Based.Xmin.axis_letter
#print axioms Liu1912.Cartan.Based.Xmin.axis_letter

#check Liu1912.Target.direct_ramified
#print axioms Liu1912.Target.direct_ramified

#check Liu1912.Target.descendQ
#print axioms Liu1912.Target.descendQ

#check Liu1912.Target.descendQ_mk
#print axioms Liu1912.Target.descendQ_mk

#check Liu1912.Target.branch_read
#print axioms Liu1912.Target.branch_read

#check Liu1912.Target.Centralizer.ramifiedAt
#print axioms Liu1912.Target.Centralizer.ramifiedAt

#check Liu1912.Target.Centralizer.ramified_class
#print axioms Liu1912.Target.Centralizer.ramified_class

#check Liu1912.Cartan.Based.Xmin.ordinaryAt
#print axioms Liu1912.Cartan.Based.Xmin.ordinaryAt

#check Liu1912.Cartan.Based.Xmin.ordinary_class
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_class

#check Liu1912.Cartan.Based.Xmin.axisAt
#print axioms Liu1912.Cartan.Based.Xmin.axisAt

#check Liu1912.Cartan.Based.Xmin.ordinary_axis
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_axis

#check Liu1912.Cartan.Based.Xmin.ordinary_letter
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_letter

#check Liu1912.Cartan.Based.Xmin.axis_generic
#print axioms Liu1912.Cartan.Based.Xmin.axis_generic

#check Liu1912.Target.cocharacter_move
#print axioms Liu1912.Target.cocharacter_move

#check Liu1912.Cartan.Based.Xmin.OrdinaryTarget
#print axioms Liu1912.Cartan.Based.Xmin.OrdinaryTarget

#check Liu1912.Cartan.Based.Xmin.ordinary_target
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_target

#check Liu1912.Cartan.Based.Xmin.BranchTarget
#print axioms Liu1912.Cartan.Based.Xmin.BranchTarget

#check Liu1912.Cartan.Based.Xmin.branch_target
#print axioms Liu1912.Cartan.Based.Xmin.branch_target

#check Liu1912.Cartan.Based.Xmin.labelled
#print axioms Liu1912.Cartan.Based.Xmin.labelled

#check Liu1912.Cartan.Based.Xmin.OrdinaryMatch
#print axioms Liu1912.Cartan.Based.Xmin.OrdinaryMatch

#check Liu1912.Cartan.Based.Xmin.RamifiedMatch
#print axioms Liu1912.Cartan.Based.Xmin.RamifiedMatch

#check Liu1912.Cartan.Based.Xmin.ordinary_from_chart
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_from_chart

#check Liu1912.Cartan.Based.Xmin.ramified_from_chart
#print axioms Liu1912.Cartan.Based.Xmin.ramified_from_chart

#check Liu1912.Cartan.Based.Xmin.Joint
#print axioms Liu1912.Cartan.Based.Xmin.Joint

#check Liu1912.Cartan.Based.Xmin.joint_of_source
#print axioms Liu1912.Cartan.Based.Xmin.joint_of_source

#check Liu1912.Cartan.Based.Xmin.change_on_roots
#print axioms Liu1912.Cartan.Based.Xmin.change_on_roots

#check Liu1912.Cartan.Based.Xmin.reflection_on_roots
#print axioms Liu1912.Cartan.Based.Xmin.reflection_on_roots

#check Liu1912.Cartan.Based.Xmin.phase_two
#print axioms Liu1912.Cartan.Based.Xmin.phase_two

#check Liu1912.Target.sheet
#print axioms Liu1912.Target.sheet

#check Liu1912.Target.evaluateLetter
#print axioms Liu1912.Target.evaluateLetter

#check Liu1912.Target.evaluate_scalar
#print axioms Liu1912.Target.evaluate_scalar

#check Liu1912.Target.evaluateMap
#print axioms Liu1912.Target.evaluateMap

#check Liu1912.Target.representative
#print axioms Liu1912.Target.representative

#check Liu1912.Target.evaluate_tensor
#print axioms Liu1912.Target.evaluate_tensor

#check Liu1912.Target.read_sheet
#print axioms Liu1912.Target.read_sheet

#check Liu1912.Target.evaluate_exponent
#print axioms Liu1912.Target.evaluate_exponent

#check Liu1912.Target.BasisAxis
#print axioms Liu1912.Target.BasisAxis

#check Liu1912.Target.single_representative
#print axioms Liu1912.Target.single_representative

#check Liu1912.Cartan.Based.Xmin.genericSheet
#print axioms Liu1912.Cartan.Based.Xmin.genericSheet

#check Liu1912.Cartan.Based.Xmin.SendsOne
#print axioms Liu1912.Cartan.Based.Xmin.SendsOne

#check Liu1912.Cartan.Based.Xmin.movedEmbedding
#print axioms Liu1912.Cartan.Based.Xmin.movedEmbedding

#check Liu1912.Cartan.Based.Xmin.sheet_move
#print axioms Liu1912.Cartan.Based.Xmin.sheet_move

#check Liu1912.Cartan.Based.Xmin.single_image
#print axioms Liu1912.Cartan.Based.Xmin.single_image

#check Liu1912.Cartan.Based.Xmin.imageOf
#print axioms Liu1912.Cartan.Based.Xmin.imageOf

#check Liu1912.Cartan.Based.Xmin.image_on_axis
#print axioms Liu1912.Cartan.Based.Xmin.image_on_axis

#check Liu1912.Cartan.Based.Xmin.prescribed_class
#print axioms Liu1912.Cartan.Based.Xmin.prescribed_class

#check Liu1912.Cartan.Based.Xmin.ordinary_psi_letter
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_psi_letter

#check Liu1912.Cartan.Based.Xmin.ordinary_at_joint
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_at_joint

#check Liu1912.Target.Checks.step
#print axioms Liu1912.Target.Checks.step

#check Liu1912.Target.Checks.opposite
#print axioms Liu1912.Target.Checks.opposite

#check Liu1912.Target.Checks.compatible_inversion
#print axioms Liu1912.Target.Checks.compatible_inversion

#check Liu1912.Target.Checks.direction_matters
#print axioms Liu1912.Target.Checks.direction_matters

#check Liu1912.Cartan.Based.Xmin.inverse_rejected
#print axioms Liu1912.Cartan.Based.Xmin.inverse_rejected

open Lean in
set_option maxHeartbeats 12000000 in
run_cmd
  let env ← getEnv
  let mods : Array Name := #[`TargetLattice, `TargetCharacters, `TargetOrder, `TargetPoints, `TargetQuotient, `TargetDeck, `TargetBaseChange, `TargetGeneric, `TargetTwist, `TargetCurve, `TargetCentralizer, `TargetGeometric, `TargetNormalized, `TargetLocal, `TargetAxis, `TargetBranch, `TargetOrdinaryAt, `TargetChange, `TargetResult, `TargetCharts, `TargetJoint, `PhaseTwo, `TargetLetter, `TargetAnchor, `TargetPsiLetter, `TargetDirection]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "Module not imported: {m}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "No constants: {m}"
    for n in names do
      let ax ← collectAxioms n
      for a in ax do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {n}"
    logInfo m!"AuditModule {m} {names.size}"

