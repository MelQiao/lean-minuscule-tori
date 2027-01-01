module

import Lean
import all ArrowDescent
import all ArrowProduct
import all ArrowGeneric
import all ArrowSheets
import all ArrowLaw
import all ArrowUnique
import all ArrowCurve
import all ArrowSpecialize
import all ArrowGeometric
import all ArrowMonomial
import all ArrowTransfer
import all ArrowInduced
import all ArrowOrder
import all ArrowOrdinary
import all ArrowSquare
import all ArrowSplitSquare
import all ArrowBranchSquare
import all ArrowWeights
import all ArrowData
import all ArrowOrdinaryAt
import all ArrowBranchAt
import all ArrowParameter
import all ArrowNaturality
import all ArrowRebase
import all ArrowSubstitution
import all ArrowRealized
import all ArrowTransport
import all ArrowChanges
import all ArrowAligned
import all ArrowChoices
import all PhaseThree
import all ArrowCases
import all ArrowClosed
import all ArrowPresentations
import all ArrowExchange
import all ArrowSigns
import all ArrowLift

/-! Selected definitions for human review. -/
#print Liu1912.CurveScheme.RegularPart
#print Liu1912.CurveScheme.ExactInertia
#print Liu1912.CurveWeilBase.Model
#print Liu1912.CurveQuotient.Presentation
#print Liu1912.CurveGlobal.Generic
#print Liu1912.CurveFibre.valuation
#print Liu1912.Cartan.Based.Xmin.Numbered
#print Liu1912.Cartan.Based.Xmin.Integral
#print Liu1912.Cartan.Based.Xmin.value
#print Liu1912.Cartan.Based.Xmin.integralDivisor
#print Liu1912.Target.Centralizer
#print Liu1912.Target.Centralizer.inducedByInner
#print Liu1912.Target.Centralizer.Normalization
#print Liu1912.Target.ByLabel
#print Liu1912.Target.Character
#print Liu1912.Target.unitTest
#print Liu1912.Target.Dominates
#print Liu1912.Target.Centralizer.neutral
#print Liu1912.Target.Centralizer.Q
#print Liu1912.Branch.psi
#print Liu1912.Unramified.psi
#print Liu1912.Arrow.pushPoint
#print Liu1912.Arrow.reading
#print Liu1912.Arrow.evaluateUnit
#print Liu1912.Arrow.onePoint
#print Liu1912.Arrow.sheetUnit
#print Liu1912.Arrow.upstairs
#print Liu1912.Arrow.Over
#print Liu1912.Arrow.sheets
#print Liu1912.Arrow.project
#print Liu1912.Arrow.GroupLaw
#print Liu1912.Arrow.Defines
#print Liu1912.Arrow.onUnits
#print Liu1912.Arrow.factor
#print Liu1912.Arrow.extendToL
#print Liu1912.Arrow.image
#print Liu1912.Arrow.ReadsAll
#print Liu1912.Arrow.Induced
#print Liu1912.Arrow.UnitsIntoNeutral
#print Liu1912.Arrow.Compared
#print Liu1912.Arrow.TraceFormula
#print Liu1912.Cartan.Based.Xmin.WeilModel
#print Liu1912.Cartan.Based.Xmin.Specifies
#print Liu1912.Cartan.Based.Xmin.Prepared
#print Liu1912.Cartan.Based.Xmin.OrdinaryConclusion
#print Liu1912.Cartan.Based.Xmin.BranchConclusion
#print Liu1912.Cartan.Based.Xmin.AtParameter
#print Liu1912.Arrow.changeOfField
#print Liu1912.Arrow.movePoint
#print Liu1912.Arrow.Compatible
#print Liu1912.Arrow.moveDiv
#print Liu1912.Arrow.substitution
#print Liu1912.Cartan.Based.Xmin.FibreDiv
#print Liu1912.Cartan.Based.Xmin.Realizes
#print Liu1912.Cartan.Based.Xmin.Changes
#print Liu1912.Cartan.Based.Xmin.ChoiceLaw
#print Liu1912.Cartan.Based.Xmin.LocalStep

#check Liu1912.Arrow.one_injective
#print axioms Liu1912.Arrow.one_injective

#check Liu1912.Arrow.fixed_tensor
#print axioms Liu1912.Arrow.fixed_tensor

#check Liu1912.Arrow.descend
#print axioms Liu1912.Arrow.descend

#check Liu1912.Arrow.pushPoint
#print axioms Liu1912.Arrow.pushPoint

#check Liu1912.Arrow.reading
#print axioms Liu1912.Arrow.reading

#check Liu1912.Arrow.readings_ext
#print axioms Liu1912.Arrow.readings_ext

#check Liu1912.Arrow.evaluateUnit
#print axioms Liu1912.Arrow.evaluateUnit

#check Liu1912.Arrow.evaluate_axis
#print axioms Liu1912.Arrow.evaluate_axis

#check Liu1912.Arrow.onePoint
#print axioms Liu1912.Arrow.onePoint

#check Liu1912.Arrow.onePoint_apply
#print axioms Liu1912.Arrow.onePoint_apply

#check Liu1912.Arrow.read_onePoint
#print axioms Liu1912.Arrow.read_onePoint

#check Liu1912.Arrow.sheetUnit
#print axioms Liu1912.Arrow.sheetUnit

#check Liu1912.Arrow.sheet_val
#print axioms Liu1912.Arrow.sheet_val

#check Liu1912.Arrow.move_eval
#print axioms Liu1912.Arrow.move_eval

#check Liu1912.Arrow.move_letter
#print axioms Liu1912.Arrow.move_letter

#check Liu1912.Arrow.upstairs
#print axioms Liu1912.Arrow.upstairs

#check Liu1912.Arrow.read_upstairs
#print axioms Liu1912.Arrow.read_upstairs

#check Liu1912.Arrow.Over
#print axioms Liu1912.Arrow.Over

#check Liu1912.Arrow.generic_arrow
#print axioms Liu1912.Arrow.generic_arrow

#check Liu1912.Arrow.generic_monomial
#print axioms Liu1912.Arrow.generic_monomial

#check Liu1912.Arrow.sheets
#print axioms Liu1912.Arrow.sheets

#check Liu1912.Arrow.sheets_tmul
#print axioms Liu1912.Arrow.sheets_tmul

#check Liu1912.Arrow.sheets_bijective
#print axioms Liu1912.Arrow.sheets_bijective

#check Liu1912.Arrow.project
#print axioms Liu1912.Arrow.project

#check Liu1912.Arrow.project_sheet
#print axioms Liu1912.Arrow.project_sheet

#check Liu1912.Arrow.project_bijective
#print axioms Liu1912.Arrow.project_bijective

#check Liu1912.Arrow.axes_exist
#print axioms Liu1912.Arrow.axes_exist

#check Liu1912.Arrow.GroupLaw
#print axioms Liu1912.Arrow.GroupLaw

#check Liu1912.Arrow.Defines
#print axioms Liu1912.Arrow.Defines

#check Liu1912.Arrow.test_monomial
#print axioms Liu1912.Arrow.test_monomial

#check Liu1912.Arrow.split_law
#print axioms Liu1912.Arrow.split_law

#check Liu1912.Arrow.group_law
#print axioms Liu1912.Arrow.group_law

#check Liu1912.Arrow.image_axis
#print axioms Liu1912.Arrow.image_axis

#check Liu1912.Arrow.onUnits
#print axioms Liu1912.Arrow.onUnits

#check Liu1912.Arrow.onUnits_point
#print axioms Liu1912.Arrow.onUnits_point

#check Liu1912.Arrow.recover_product
#print axioms Liu1912.Arrow.recover_product

#check Liu1912.Arrow.has_specification
#print axioms Liu1912.Arrow.has_specification

#check Liu1912.Arrow.unique_from_lattice
#print axioms Liu1912.Arrow.unique_from_lattice

#check Liu1912.Arrow.curve_sheets
#print axioms Liu1912.Arrow.curve_sheets

#check Liu1912.Arrow.curve_fixed
#print axioms Liu1912.Arrow.curve_fixed

#check Liu1912.Arrow.from_curve
#print axioms Liu1912.Arrow.from_curve

#check Liu1912.Arrow.sheet_change
#print axioms Liu1912.Arrow.sheet_change

#check Liu1912.Arrow.specialize_monomial
#print axioms Liu1912.Arrow.specialize_monomial

#check Liu1912.Arrow.factor
#print axioms Liu1912.Arrow.factor

#check Liu1912.Arrow.factor_val
#print axioms Liu1912.Arrow.factor_val

#check Liu1912.Arrow.extendToL
#print axioms Liu1912.Arrow.extendToL

#check Liu1912.Arrow.factor_sheet
#print axioms Liu1912.Arrow.factor_sheet

#check Liu1912.Arrow.local_read
#print axioms Liu1912.Arrow.local_read

#check Liu1912.Arrow.image
#print axioms Liu1912.Arrow.image

#check Liu1912.Arrow.image_point
#print axioms Liu1912.Arrow.image_point

#check Liu1912.Arrow.image_rational
#print axioms Liu1912.Arrow.image_rational

#check Liu1912.Arrow.geometric_read
#print axioms Liu1912.Arrow.geometric_read

#check Liu1912.Arrow.ReadsAll
#print axioms Liu1912.Arrow.ReadsAll

#check Liu1912.Arrow.reads_all
#print axioms Liu1912.Arrow.reads_all

#check Liu1912.Arrow.word_read
#print axioms Liu1912.Arrow.word_read

#check Liu1912.Arrow.pull_nest
#print axioms Liu1912.Arrow.pull_nest

#check Liu1912.Arrow.monomial
#print axioms Liu1912.Arrow.monomial

#check Liu1912.Arrow.gives_transfer
#print axioms Liu1912.Arrow.gives_transfer

#check Liu1912.Arrow.transfer_image
#print axioms Liu1912.Arrow.transfer_image

#check Liu1912.Arrow.ramified_onto
#print axioms Liu1912.Arrow.ramified_onto

#check Liu1912.Arrow.Induced
#print axioms Liu1912.Arrow.Induced

#check Liu1912.Arrow.UnitsIntoNeutral
#print axioms Liu1912.Arrow.UnitsIntoNeutral

#check Liu1912.Arrow.representatives
#print axioms Liu1912.Arrow.representatives

#check Liu1912.Arrow.unique_descent
#print axioms Liu1912.Arrow.unique_descent

#check Liu1912.Arrow.independent
#print axioms Liu1912.Arrow.independent

#check Liu1912.Arrow.same_class
#print axioms Liu1912.Arrow.same_class

#check Liu1912.Arrow.onto_divisors
#print axioms Liu1912.Arrow.onto_divisors

#check Liu1912.Arrow.neutral_iff
#print axioms Liu1912.Arrow.neutral_iff

#check Liu1912.Arrow.regular_units
#print axioms Liu1912.Arrow.regular_units

#check Liu1912.Arrow.tuples
#print axioms Liu1912.Arrow.tuples

#check Liu1912.Arrow.ordinary_product
#print axioms Liu1912.Arrow.ordinary_product

#check Liu1912.Arrow.ordinary_onto
#print axioms Liu1912.Arrow.ordinary_onto

#check Liu1912.Arrow.Compared
#print axioms Liu1912.Arrow.Compared

#check Liu1912.Arrow.compare
#print axioms Liu1912.Arrow.compare

#check Liu1912.Arrow.kernel_transport
#print axioms Liu1912.Arrow.kernel_transport

#check Liu1912.Arrow.sum_coeff
#print axioms Liu1912.Arrow.sum_coeff

#check Liu1912.Arrow.split_divisor
#print axioms Liu1912.Arrow.split_divisor

#check Liu1912.Arrow.split_square
#print axioms Liu1912.Arrow.split_square

#check Liu1912.Arrow.ordinary_compare
#print axioms Liu1912.Arrow.ordinary_compare

#check Liu1912.Arrow.branch_square
#print axioms Liu1912.Arrow.branch_square

#check Liu1912.Arrow.ramified_compare
#print axioms Liu1912.Arrow.ramified_compare

#check Liu1912.Arrow.ordinary_weights
#print axioms Liu1912.Arrow.ordinary_weights

#check Liu1912.Arrow.TraceFormula
#print axioms Liu1912.Arrow.TraceFormula

#check Liu1912.Arrow.reflected_weights
#print axioms Liu1912.Arrow.reflected_weights

#check Liu1912.Cartan.Based.Xmin.WeilModel
#print axioms Liu1912.Cartan.Based.Xmin.WeilModel

#check Liu1912.Cartan.Based.Xmin.Specifies
#print axioms Liu1912.Cartan.Based.Xmin.Specifies

#check Liu1912.Cartan.Based.Xmin.Prepared
#print axioms Liu1912.Cartan.Based.Xmin.Prepared

#check Liu1912.Cartan.Based.Xmin.prepare
#print axioms Liu1912.Cartan.Based.Xmin.prepare

#check Liu1912.Cartan.Based.Xmin.OrdinaryConclusion
#print axioms Liu1912.Cartan.Based.Xmin.OrdinaryConclusion

#check Liu1912.Cartan.Based.Xmin.finish_ordinary
#print axioms Liu1912.Cartan.Based.Xmin.finish_ordinary

#check Liu1912.Cartan.Based.Xmin.BranchConclusion
#print axioms Liu1912.Cartan.Based.Xmin.BranchConclusion

#check Liu1912.Cartan.Based.Xmin.finish_ramified
#print axioms Liu1912.Cartan.Based.Xmin.finish_ramified

#check Liu1912.Cartan.Based.Xmin.AtParameter
#print axioms Liu1912.Cartan.Based.Xmin.AtParameter

#check Liu1912.Cartan.Based.Xmin.at_parameter
#print axioms Liu1912.Cartan.Based.Xmin.at_parameter

#check Liu1912.Arrow.changeOfField
#print axioms Liu1912.Arrow.changeOfField

#check Liu1912.Arrow.movePoint
#print axioms Liu1912.Arrow.movePoint

#check Liu1912.Arrow.move_image
#print axioms Liu1912.Arrow.move_image

#check Liu1912.Arrow.move_ambient
#print axioms Liu1912.Arrow.move_ambient

#check Liu1912.Arrow.Compatible
#print axioms Liu1912.Arrow.Compatible

#check Liu1912.Arrow.descend_change
#print axioms Liu1912.Arrow.descend_change

#check Liu1912.Arrow.moveDiv
#print axioms Liu1912.Arrow.moveDiv

#check Liu1912.Arrow.same_orders
#print axioms Liu1912.Arrow.same_orders

#check Liu1912.Arrow.move_label
#print axioms Liu1912.Arrow.move_label

#check Liu1912.Arrow.move_word
#print axioms Liu1912.Arrow.move_word

#check Liu1912.Arrow.translate_back
#print axioms Liu1912.Arrow.translate_back

#check Liu1912.Arrow.move_rel
#print axioms Liu1912.Arrow.move_rel

#check Liu1912.Arrow.substitution
#print axioms Liu1912.Arrow.substitution

#check Liu1912.Arrow.substitution_self
#print axioms Liu1912.Arrow.substitution_self

#check Liu1912.Arrow.substitution_above
#print axioms Liu1912.Arrow.substitution_above

#check Liu1912.Cartan.Based.Xmin.FibreDiv
#print axioms Liu1912.Cartan.Based.Xmin.FibreDiv

#check Liu1912.Cartan.Based.Xmin.Realizes
#print axioms Liu1912.Cartan.Based.Xmin.Realizes

#check Liu1912.Cartan.Based.Xmin.ordinary_realized
#print axioms Liu1912.Cartan.Based.Xmin.ordinary_realized

#check Liu1912.Cartan.Based.Xmin.ramified_realized
#print axioms Liu1912.Cartan.Based.Xmin.ramified_realized

#check Liu1912.Cartan.Based.Xmin.realizes_unique
#print axioms Liu1912.Cartan.Based.Xmin.realizes_unique

#check Liu1912.Cartan.Based.Xmin.transport
#print axioms Liu1912.Cartan.Based.Xmin.transport

#check Liu1912.Cartan.Based.Xmin.Changes
#print axioms Liu1912.Cartan.Based.Xmin.Changes

#check Liu1912.Cartan.Based.Xmin.changes
#print axioms Liu1912.Cartan.Based.Xmin.changes

#check Liu1912.Cartan.Based.Xmin.at_split
#print axioms Liu1912.Cartan.Based.Xmin.at_split

#check Liu1912.Cartan.Based.Xmin.at_branch
#print axioms Liu1912.Cartan.Based.Xmin.at_branch

#check Liu1912.Cartan.Based.Xmin.ChoiceLaw
#print axioms Liu1912.Cartan.Based.Xmin.ChoiceLaw

#check Liu1912.Cartan.Based.Xmin.choice_law
#print axioms Liu1912.Cartan.Based.Xmin.choice_law

#check Liu1912.Cartan.Based.Xmin.LocalStep
#print axioms Liu1912.Cartan.Based.Xmin.LocalStep

#check Liu1912.Cartan.Based.Xmin.phase_three
#print axioms Liu1912.Cartan.Based.Xmin.phase_three

#check Liu1912.Cartan.Based.Xmin.local_D4
#print axioms Liu1912.Cartan.Based.Xmin.local_D4

#check Liu1912.Cartan.Based.Xmin.local_E6
#print axioms Liu1912.Cartan.Based.Xmin.local_E6

#check Liu1912.Cartan.Based.Xmin.over_closure
#print axioms Liu1912.Cartan.Based.Xmin.over_closure

#check Liu1912.Arrow.same_unit
#print axioms Liu1912.Arrow.same_unit

#check Liu1912.Arrow.same_map
#print axioms Liu1912.Arrow.same_map

#check Liu1912.Arrow.detects_pair
#print axioms Liu1912.Arrow.detects_pair

#check Liu1912.Arrow.twist_distinguishes
#print axioms Liu1912.Arrow.twist_distinguishes

#check Liu1912.Arrow.read_axis
#print axioms Liu1912.Arrow.read_axis

#check Liu1912.Arrow.swap_test
#print axioms Liu1912.Arrow.swap_test

#check Liu1912.Cartan.Based.Xmin.same_map_both_signs
#print axioms Liu1912.Cartan.Based.Xmin.same_map_both_signs

#check Liu1912.Cartan.Based.Xmin.wrong_lift_test
#print axioms Liu1912.Cartan.Based.Xmin.wrong_lift_test

open Lean in
set_option maxHeartbeats 12000000 in
run_cmd
  let env ← getEnv
  let mods : Array Name := #[`ArrowDescent, `ArrowProduct, `ArrowGeneric, `ArrowSheets, `ArrowLaw, `ArrowUnique, `ArrowCurve, `ArrowSpecialize, `ArrowGeometric, `ArrowMonomial, `ArrowTransfer, `ArrowInduced, `ArrowOrder, `ArrowOrdinary, `ArrowSquare, `ArrowSplitSquare, `ArrowBranchSquare, `ArrowWeights, `ArrowData, `ArrowOrdinaryAt, `ArrowBranchAt, `ArrowParameter, `ArrowNaturality, `ArrowRebase, `ArrowSubstitution, `ArrowRealized, `ArrowTransport, `ArrowChanges, `ArrowAligned, `ArrowChoices, `PhaseThree, `ArrowCases, `ArrowClosed, `ArrowPresentations, `ArrowExchange, `ArrowSigns, `ArrowLift]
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

