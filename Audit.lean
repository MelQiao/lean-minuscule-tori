module

import Lean
import all Solution
import all Instances
import all Divisors
import all Ramification
import all Laurent
import all FixedField
import all Frames
import all Surjection
import all Descent
import all LocalPoints
import all Unramified
import all FibreQuotient
import all GenericSheets
import all DiscInvariants
import all LocalFactors
import all SheetOrders
import all IntegralOrders
import all ProductPlace
import all Nonbranch
import all SheetSplit
import all WeilPoints
import all WeilChart
import all CanonicalSource
import all AffineSource
import all NonbranchAffine
import all PuncturedProduct
import all CompletionCRT
import all CompletionTensor
import all CompletedFibre
import all InertiaLift
import all CompletedOrder
import all CompletedSource
import all FormalMap
import all CurveIndex
import all CurveDisc
import all FixedParameter
import all CurvePullback
import all CurveCoordinates
import all CurveParameter
import all CurveQuotient
import all CurveQuotientIndex
import all CurveBase
import all CurveTowers
import all CurveWeilBase
import all CurveWeilUniversal
import all CurveWeil
import all CurveFormal
import all CurveModel
import all CurveSource
import all CurveComparison
import all CurveScheme
import all CurveSchemeCover
import all CurveSchemeStalk
import all CurveSchemeFibre
import all CurveSchemeParameter
import all CurveSchemeAction
import all CurveSchemeSmooth
import all CurveGeneric
import all CurveGenericFibre
import all CurveGenericScheme
import all CurveSchemeDegree
import all CurveSchemeMap
import all CurveSchemeChart
import all CurveCover
import all CurveSchemeComparison
import all CurveSmoothLocal
import all CurveConnected
import all CurveProjective
import all CurveOpenModel
import all CurveExtendSections
import all CurveExtendMap
import all CurveExtend
import all CurveExtendOpen
import all CurveRegularModel
import all CurveTestFunction
import all CurveTransport
import all CurveSpec
import all CurveSpecStalk
import all CurveSpecFormal
import all CurveSpecOpen
import all CurveSpecChart
import all CurveSpecCover
import all CurveStalkTransport
import all CurveInvariantAway
import all CurveTensor
import all CurveTensorScheme
import all CurveTensorChart
import all CurveTensorModel
import all CurveQuotientDiagram
import all CurveQuotientGlue
import all CurveQuotientLabel
import all CurveQuotientFinite
import all CurveFibrePoints
import all CurveQuotientPoints
import all CurveQuotientDescAffine
import all CurveQuotientDescChart
import all CurveQuotientDesc
import all CurveQuotientFormal
import all CurveQuotientMove
import all CurveProjection
import all CurveQuotientStalk
import all CurveQuotientChart
import all CurveQuotientLocal
import all CurveQuotientTest
import all CurveWeights
import all CurveCounts
import all CurveGeometric
import all CurveSupport
import all CurveDivisors
import all CurveCoequalizer
import all CurveSanity
import all CurveTube
import all CurveGlobalField
import all CurveGlobalSplit
import all CurveGlobal
import all CurveMeromorphic
import all CurveOrders
import all CurveRead
import all CurveValues
import all CurveValuation
import all CurveRealization
import all CurvePresent
import all CurvePuncture
import all CurveInvert
import all CurveExamples
import all CurveChecks
import all CurveCanonical
import all CurveIdentify
import all CurveDenseModel
import all CurveLaurentMap
import all CurveTensorGerm
import all CurveChange
import all CurveMeromorphicMove
import all CurveUnits
import all CurveResult
import all CurveDenseDimension
import all CurveExtendProper
import all CurveModelProjection
import all CurveModelOpen
import all CurveBoundary
import all CurveCompatibility
import all CurveMissingPoint
import all CurveFromOpen
import all CurveGenericPoint
import all CurveOpenPoint
import all CurvePointsOver
import all CurveReflection
import all CurveIntegralLift
import all CurveMonodromy
import all CurveRecover
import all CurvePointChart
import all CurveExpansionRigid
import all CurveSchemePoint
import all CurveFieldPoint
import all CurveGenericArrow
import all CurvePointReturn
import all CurveGaloisPoint
import all CurveQuadraticExtension
import all CurveGaloisLabels
import all CurveCameralDescent
import all CurveDiagram
import all CurveGenerators
import all CurveWeyl
import all CurveConjugation
import all CurveLocalReflection
import all CurveBranchInput
import all CurveAtPoint
import all CurveFromRegular
import all CurveOneGeneric
import all CurveTameParameter
import all CurveDiscDeck
import all CurveRotation
import all CurveRootCycle
import all CurveRootSigns
import all CurveRootWall
import all CurveRootAverage
import all CurveCartan
import all CurveDiscriminant
import all CurveRootPair
import all CurveCartanOpen
import all CurveRootLattice
import all CurveRootGroup
import all CurveRootWord
import all CurveRootChamber
import all CurveRootFree
import all CurveComponent
import all CurveComponentConnect
import all CurveComponentModel
import all CurveProperUnit
import all CurveRootVanish
import all CurveGenericSection
import all CurveCartanFrame
import all CurveCartanRead
import all CurveComponentRoot
import all CurveAtlas
import all CurveAtlasZero
import all CurveAuxiliary
import all CurveAtlasRoot
import all CurveAtlasConnected
import all CurveOddUnit
import all CurveRootParameter
import all CurveAtlasParameter
import all CurveAtlasSource
import all CurveWeylImage
import all CurveDiagramGroup
import all CurveCartanAlgebra
import all CurveCartanDisc
import all CurveDiagramPull
import all CurveDiagramDescend
import all CurveCartanTensor
import all CurveJoint
import all CurveCartanSection
import all CurveTwistedFrame
import all CurveTwistedAtlas
import all CurvePairs
import all CurveRootConjugate
import all CurveChosenPoint
import all CurveTwistedMove
import all CurveCanonicalForms
import all CurveSquareOver
import all CurveChosenSource
import all CurveFreeAction
import all CurveInvariantChange
import all CurveFreeRegular
import all CurvePairAlgebra
import all CurvePairSpace
import all CurveMinTable
import all CurveMinGraph
import all CurveMinRoots
import all CurveMinCover
import all CurveMinCriterion
import all CurveMinAction
import all CurveMinPinned
import all CurveMinTwist
import all CurveDiagramEdges
import all CurveRegularAffine
import all CurveWeylFibre
import all CurveFullFibre
import all CurveRegularPairs
import all CurveZeroPower
import all CurveDifferentials
import all CurveCanonicalPower
import all CurveFrameRestriction
import all CurveLocalFrame
import all CurveFrameAtlas
import all CurveHomogeneous
import all CurveTorsorGraph
import all CurveAtlasEquiv
import all CurveConstruction
import all CurveCases
import all CurveMinIntegral
import all CurveMinNatural
import all CurveMinLift
import all CurveMinRelation
import all CurveMinActual
import all CurveRelabel
import all CurveIntegralQuotient
import all CurveWeilField
import all CurveWeilEvaluation
import all CurveWeilNegative
import all CurveWeilSource
import all CurveIntegralRead
import all CurveExact
import all CurveIntegralExact
import all CurveWeilAt
import all CurveMinSpan
import all CurveWeilOrdinary
import all CurveControlExamples
import all CurveNormalSections
import all CurveNormalChart
import all CurveNormalModel
import all CurveNormalOpen
import all CurveNormalSmooth
import all CurveCompactify
import all CurveNormalConnected
import all CurveQuotientSmooth
import all CurveQuotientProper
import all CurvePairFinite
import all CurvePairModel
import all CurveOpenConstruction
import all CurveInvariantGrade
import all CurveDilation
import all CurveWeightedChange
import all CurvePairTransition
import all CurvePairSymmetry
import all CurvePairGlue
import all CurvePairGlobal
import all CurvePairAction
import all CurvePairCoords
import all CurvePairRestriction
import all CurvePairInterface
import all CurvePairLinear
import all CurvePairProducts
import all CurvePairForms
import all CurvePairFamilies
import all CurveFrameRatio
import all CurveHitSection
import all CurveHitAction
import all CurveHitCocycle
import all CurveHitDisc
import all CurveHitRegular
import all CurveHitCenters
import all CurveHitSource
import all CurveHitCases
import all CurveAdjoint
import all CurveChevalley
import all CurveInterpolation
import all CurveSlice
import all CurveSliceAction
import all CurveSliceWeight
import all CurveHitComponent
import all CurveSliceSection
import all CurveSliceDisc
import all CurveHitTensor
import all CurveHitTensorMap
import all CurveHitDifferential
import all CurveHitComponentEquiv
import all CurveHitGlue
import all CurveHitAtlasEquiv
import all CurveHitTensorChecks
import all CurveKostant
import all CurveKostantInverse
import all CurveKostantGlue
import all CurveHitchin
import all CurveHitchinCases
import all CurveHitBasis
import all CurveHitGraded
import all CurveWeilAtPoint
import all CurveAllParameters
import all CurveSameModel
import all CurveSameRoot
import all CurveMarkedModel
import all CurveDirectCover
import all CurveDirectSource
import all CurveLieGrade
import all CurvePinning
import all CurvePrincipalAction
import all CurvePrincipalDiagram
import all CurvePrincipalSpace
import all CurvePrincipalPieces
import all CurvePrincipalSlice
import all CurvePrincipalPoint
import all CurvePrincipalFrame
import all CurvePrincipalDiamond
import all CurvePrincipalCases
import all CurveSquareChange
import all CurveWithChart
import all CurveBothSigns
import all CurveHitAssociated
import all CurveHitTwist
import all CurveHitTwistEquiv
import all CurveHitAssociatedGlue
import all CurveHitTwistGlue
import all CurveHitTwistLinear
import all CurveHitAssociatedBasis
import all CurveHitAssociatedGraded
import all CurvePrincipalAssociated
import all CurveHitReverseCheck
import all CurveLieIdentification
import all CurvePrincipalTriple
import all CurveLieTensor
import all CurveWeilChange
import all CurveIntegralOrders
import all CurveWeilSpecialization
import all CurveAnySign
import all CurveRootHeight
import all CurveStalkIndex
import all CurveStalkLabels
import all CurveStalkRoot
import all CurveStalkBranch
import all CurveStalkObstruction
import all CurveHeightTable
import all CurveRootTransport
import all CurveEtaleUnique
import all CurveEtaleChoice
import all CurveEtaleFactor
import all CurveSignDependence
import all CurveWeilMove
import all CurveWeilParameter
import all CurveProjectionSwap
import all CurveOverChoice
import all CurveCompatibleCover
import all CurvePrescribed
import all CurvePrescribedMap
import all CurvePrincipalEF
import all CurvePrincipalComplement
import all CurvePrincipalMultiplicity
import all CurveRootComparison
import all CurveRootDirect
import all CurveStalkNonSquare
import all CurveEtaleSplit
import all CurveEtaleTranslate
import all CurveAllSheets
import all CurveReadGerm
import all CurvePairGerm
import all CurvePairExtension
import all CurvePairValues
import all CurvePrincipalKernel
import all CurveGeckBasis
import all CurveAllModels
import all CurvePrincipalModels
import all CurveFormalValues
import all CurvePairRealization
import all PhaseOne
import all PhaseOneWeights

/-! Selected definitions for human review. -/
#print Liu1912.Table.conclusion
#print Liu1912.Data.relPrime
#print Liu1912.Data.rel
#print Liu1912.degree
#print Liu1912.Fibres
#print Liu1912.Fibres.Result
#print Liu1912.Fibres.localSum
#print Liu1912.Fibres.differences
#print Liu1912.Disc
#print Liu1912.Branch
#print Liu1912.Branch.orbit
#print Liu1912.Branch.push
#print Liu1912.Branch.characters
#print Liu1912.Branch.act
#print Liu1912.Branch.torus
#print Liu1912.Branch.orders
#print Liu1912.Branch.Q
#print Liu1912.Branch.reduce
#print Liu1912.Branch.product
#print Liu1912.Branch.param
#print Liu1912.Branch.psi
#print Liu1912.Branch.pullOrder
#print Liu1912.Quadratic.twist
#print Liu1912.Quadratic.disc
#print Liu1912.Frame
#print Liu1912.Frame.project
#print Liu1912.Frame.sectionMap
#print Liu1912.Quadratic.K
#print Liu1912.Quadratic.Chart
#print Liu1912.Quadratic.Chart.rational
#print Liu1912.AffineTorus
#print Liu1912.AffineTorus.integral
#print Liu1912.Source
#print Liu1912.Transfer
#print Liu1912.Transfer.Induces
#print Liu1912.Transfer.Result
#print Liu1912.Unramified.psi
#print Liu1912.CurveScheme.RegularPart
#print Liu1912.Table.LocalData
#print Liu1912.Table.Checked
#print Liu1912.Table.IsReflection
#print Liu1912.Cartan.Based.Xmin.Numbered
#print Liu1912.Cartan.Based.Xmin.Integral
#print Liu1912.Cartan.Based.Xmin.labelAction
#print Liu1912.CurveScheme.ExactInertia
#print Liu1912.CurveScheme.SourceComparison
#print Liu1912.CurveScheme.FixedBase.ForParameter
#print Liu1912.CurveScheme.FixedBase.OrdinaryWeil
#print Liu1912.CurveScheme.FixedBase.RamifiedWeil
#print Liu1912.CurveScheme.SignedComparison
#print Liu1912.CurveScheme.ChangeUnit
#print Liu1912.CurveQuotient.pullAt
#print Liu1912.CurveQuotient.Ordinary
#print Liu1912.CurveWeilBase.Model
#print Liu1912.CurveScheme.BranchChart
#print Liu1912.CurveQuotient.TwoMaps
#print Liu1912.CurveQuotient.Reflected
#print Liu1912.CurveQuotient.Presentation
#print Liu1912.CurveGlobal.Generic
#print Liu1912.CurveFibre.valuation
#print Liu1912.CurveFibre.regularUnits
#print Liu1912.Weil

#check Liu1912.Words
#print axioms Liu1912.Words

#check Liu1912.degree
#print axioms Liu1912.degree

#check Liu1912.degree_of
#print axioms Liu1912.degree_of

#check Liu1912.on_letters
#print axioms Liu1912.on_letters

#check Liu1912.degree_map
#print axioms Liu1912.degree_map

#check Liu1912.Connected
#print axioms Liu1912.Connected

#check Liu1912.Data
#print axioms Liu1912.Data

#check Liu1912.Data.value
#print axioms Liu1912.Data.value

#check Liu1912.Data.root
#print axioms Liu1912.Data.root

#check Liu1912.Data.edge
#print axioms Liu1912.Data.edge

#check Liu1912.Data.rot
#print axioms Liu1912.Data.rot

#check Liu1912.Data.value_of
#print axioms Liu1912.Data.value_of

#check Liu1912.Data.rot_of
#print axioms Liu1912.Data.rot_of

#check Liu1912.Data.edge_of
#print axioms Liu1912.Data.edge_of

#check Liu1912.Data.value_edge
#print axioms Liu1912.Data.value_edge

#check Liu1912.Data.degree_edge
#print axioms Liu1912.Data.degree_edge

#check Liu1912.Data.degree_rot
#print axioms Liu1912.Data.degree_rot

#check Liu1912.Data.relPrime
#print axioms Liu1912.Data.relPrime

#check Liu1912.Data.rel
#print axioms Liu1912.Data.rel

#check Liu1912.Data.Actions
#print axioms Liu1912.Data.Actions

#check Liu1912.Data.auxiliary
#print axioms Liu1912.Data.auxiliary

#check Liu1912.Data.q
#print axioms Liu1912.Data.q

#check Liu1912.Data.q_zero
#print axioms Liu1912.Data.q_zero

#check Liu1912.Data.q_prime
#print axioms Liu1912.Data.q_prime

#check Liu1912.Data.q_edge
#print axioms Liu1912.Data.q_edge

#check Liu1912.Data.upper
#print axioms Liu1912.Data.upper

#check Liu1912.Data.descend
#print axioms Liu1912.Data.descend

#check Liu1912.Data.simple_eq
#print axioms Liu1912.Data.simple_eq

#check Liu1912.Data.rot_eq
#print axioms Liu1912.Data.rot_eq

#check Liu1912.Data.rot_simple
#print axioms Liu1912.Data.rot_simple

#check Liu1912.Data.rot_edge
#print axioms Liu1912.Data.rot_edge

#check Liu1912.Data.invariant_zero
#print axioms Liu1912.Data.invariant_zero

#check Liu1912.Data.exponent_zero
#print axioms Liu1912.Data.exponent_zero

#check Liu1912.Data.degree_lift
#print axioms Liu1912.Data.degree_lift

#check Liu1912.Data.all_degrees
#print axioms Liu1912.Data.all_degrees

#check Liu1912.Data.e6
#print axioms Liu1912.Data.e6

#check Liu1912.Data.d4
#print axioms Liu1912.Data.d4

#check Liu1912.axis
#print axioms Liu1912.axis

#check Liu1912.axis_coeff
#print axioms Liu1912.axis_coeff

#check Liu1912.axis_independent
#print axioms Liu1912.axis_independent

#check Liu1912.axis_range
#print axioms Liu1912.axis_range

#check Liu1912.connected_of_descent
#print axioms Liu1912.connected_of_descent

#check Liu1912.neighbours
#print axioms Liu1912.neighbours

#check Liu1912.row
#print axioms Liu1912.row

#check Liu1912.Table
#print axioms Liu1912.Table

#check Liu1912.Table.roots
#print axioms Liu1912.Table.roots

#check Liu1912.Table.data
#print axioms Liu1912.Table.data

#check Liu1912.Table.scaled
#print axioms Liu1912.Table.scaled

#check Liu1912.Table.diagram_preserves
#print axioms Liu1912.Table.diagram_preserves

#check Liu1912.Table.Move
#print axioms Liu1912.Table.Move

#check Liu1912.Table.Reflection
#print axioms Liu1912.Table.Reflection

#check Liu1912.Table.simple_preserves
#print axioms Liu1912.Table.simple_preserves

#check Liu1912.Table.actions
#print axioms Liu1912.Table.actions

#check Liu1912.Table.cyclic_actions
#print axioms Liu1912.Table.cyclic_actions

#check Liu1912.D4.weights
#print axioms Liu1912.D4.weights

#check Liu1912.D4.reflections
#print axioms Liu1912.D4.reflections

#check Liu1912.D4.cycle
#print axioms Liu1912.D4.cycle

#check Liu1912.D4.pairing
#print axioms Liu1912.D4.pairing

#check Liu1912.D4.table
#print axioms Liu1912.D4.table

#check Liu1912.D4.swap
#print axioms Liu1912.D4.swap

#check Liu1912.E6.weights
#print axioms Liu1912.E6.weights

#check Liu1912.E6.reflections
#print axioms Liu1912.E6.reflections

#check Liu1912.E6.cycle
#print axioms Liu1912.E6.cycle

#check Liu1912.E6.pairing
#print axioms Liu1912.E6.pairing

#check Liu1912.E6.table
#print axioms Liu1912.E6.table

#check Liu1912.Table.conclusion
#print axioms Liu1912.Table.conclusion

#check Liu1912.D4.triality
#print axioms Liu1912.D4.triality

#check Liu1912.D4.cyclic
#print axioms Liu1912.D4.cyclic

#check Liu1912.D4.symmetric
#print axioms Liu1912.D4.symmetric

#check Liu1912.E6.cyclic
#print axioms Liu1912.E6.cyclic

#check Liu1912.Table.LocalData
#print axioms Liu1912.Table.LocalData

#check Liu1912.Table.coord
#print axioms Liu1912.Table.coord

#check Liu1912.Table.coord_row
#print axioms Liu1912.Table.coord_row

#check Liu1912.Table.reflect_diff
#print axioms Liu1912.Table.reflect_diff

#check Liu1912.Table.anti
#print axioms Liu1912.Table.anti

#check Liu1912.Table.correct
#print axioms Liu1912.Table.correct

#check Liu1912.Fibres
#print axioms Liu1912.Fibres

#check Liu1912.Fibres.localSum
#print axioms Liu1912.Fibres.localSum

#check Liu1912.Fibres.differences
#print axioms Liu1912.Fibres.differences

#check Liu1912.Fibres.diff_mem
#print axioms Liu1912.Fibres.diff_mem

#check Liu1912.Fibres.reflection_preserves
#print axioms Liu1912.Fibres.reflection_preserves

#check Liu1912.Fibres.rel_zero
#print axioms Liu1912.Fibres.rel_zero

#check Liu1912.Fibres.local_kernel
#print axioms Liu1912.Fibres.local_kernel

#check Liu1912.Fibres.diff_le
#print axioms Liu1912.Fibres.diff_le

#check Liu1912.Fibres.collapse
#print axioms Liu1912.Fibres.collapse

#check Liu1912.Fibres.kill_prime
#print axioms Liu1912.Fibres.kill_prime

#check Liu1912.Fibres.compare
#print axioms Liu1912.Fibres.compare

#check Liu1912.Fibres.picard
#print axioms Liu1912.Fibres.picard

#check Liu1912.Fibres.adjust
#print axioms Liu1912.Fibres.adjust

#check Liu1912.Fibres.Result
#print axioms Liu1912.Fibres.Result

#check Liu1912.Fibres.assemble
#print axioms Liu1912.Fibres.assemble

#check Liu1912.D4.localData
#print axioms Liu1912.D4.localData

#check Liu1912.E6.localData
#print axioms Liu1912.E6.localData

#check Liu1912.D4.cyclic_divisors
#print axioms Liu1912.D4.cyclic_divisors

#check Liu1912.D4.symmetric_divisors
#print axioms Liu1912.D4.symmetric_divisors

#check Liu1912.E6.cyclic_divisors
#print axioms Liu1912.E6.cyclic_divisors

#check Liu1912.Disc
#print axioms Liu1912.Disc

#check Liu1912.Branch
#print axioms Liu1912.Branch

#check Liu1912.Branch.inv
#print axioms Liu1912.Branch.inv

#check Liu1912.Branch.orbit
#print axioms Liu1912.Branch.orbit

#check Liu1912.Branch.Point
#print axioms Liu1912.Branch.Point

#check Liu1912.Branch.proj
#print axioms Liu1912.Branch.proj

#check Liu1912.Branch.proj_eq
#print axioms Liu1912.Branch.proj_eq

#check Liu1912.Branch.Div
#print axioms Liu1912.Branch.Div

#check Liu1912.Branch.push
#print axioms Liu1912.Branch.push

#check Liu1912.Branch.onto
#print axioms Liu1912.Branch.onto

#check Liu1912.Branch.degree_push
#print axioms Liu1912.Branch.degree_push

#check Liu1912.Branch.fixed
#print axioms Liu1912.Branch.fixed

#check Liu1912.Branch.characters
#print axioms Liu1912.Branch.characters

#check Liu1912.Branch.separate
#print axioms Liu1912.Branch.separate

#check Liu1912.Branch.act
#print axioms Liu1912.Branch.act

#check Liu1912.Branch.torus
#print axioms Liu1912.Branch.torus

#check Liu1912.Branch.orders
#print axioms Liu1912.Branch.orders

#check Liu1912.Branch.Q
#print axioms Liu1912.Branch.Q

#check Liu1912.Branch.reduce
#print axioms Liu1912.Branch.reduce

#check Liu1912.Branch.reduce_eq
#print axioms Liu1912.Branch.reduce_eq

#check Liu1912.Branch.product
#print axioms Liu1912.Branch.product

#check Liu1912.Branch.product_order
#print axioms Liu1912.Branch.product_order

#check Liu1912.Branch.param
#print axioms Liu1912.Branch.param

#check Liu1912.Branch.equivariant
#print axioms Liu1912.Branch.equivariant

#check Liu1912.Branch.off
#print axioms Liu1912.Branch.off

#check Liu1912.Branch.singleton
#print axioms Liu1912.Branch.singleton

#check Liu1912.Branch.pair
#print axioms Liu1912.Branch.pair

#check Liu1912.Branch.image
#print axioms Liu1912.Branch.image

#check Liu1912.Branch.image_order
#print axioms Liu1912.Branch.image_order

#check Liu1912.Branch.independent
#print axioms Liu1912.Branch.independent

#check Liu1912.Branch.units
#print axioms Liu1912.Branch.units

#check Liu1912.Branch.psi
#print axioms Liu1912.Branch.psi

#check Liu1912.Branch.representative
#print axioms Liu1912.Branch.representative

#check Liu1912.Branch.psi_push
#print axioms Liu1912.Branch.psi_push

#check Liu1912.Branch.valuation
#print axioms Liu1912.Branch.valuation

#check Liu1912.Branch.test
#print axioms Liu1912.Branch.test

#check Liu1912.Branch.kernel
#print axioms Liu1912.Branch.kernel

#check Liu1912.Branch.pullOrder
#print axioms Liu1912.Branch.pullOrder

#check Liu1912.Branch.param_order
#print axioms Liu1912.Branch.param_order

#check Liu1912.Branch.series
#print axioms Liu1912.Branch.series

#check Liu1912.Branch.series_equivariant
#print axioms Liu1912.Branch.series_equivariant

#check Liu1912.Branch.series_order
#print axioms Liu1912.Branch.series_order

#check Liu1912.Branch.series_product
#print axioms Liu1912.Branch.series_product

#check Liu1912.Branch.realize
#print axioms Liu1912.Branch.realize

#check Liu1912.Branch.descent
#print axioms Liu1912.Branch.descent

#check Liu1912.Branch.global_test
#print axioms Liu1912.Branch.global_test

#check Liu1912.Quadratic.L
#print axioms Liu1912.Quadratic.L

#check Liu1912.Quadratic.U
#print axioms Liu1912.Quadratic.U

#check Liu1912.Quadratic.twist
#print axioms Liu1912.Quadratic.twist

#check Liu1912.Quadratic.twist_coeff
#print axioms Liu1912.Quadratic.twist_coeff

#check Liu1912.Quadratic.support_twist
#print axioms Liu1912.Quadratic.support_twist

#check Liu1912.Quadratic.twist_mul
#print axioms Liu1912.Quadratic.twist_mul

#check Liu1912.Quadratic.twist_twice
#print axioms Liu1912.Quadratic.twist_twice

#check Liu1912.Quadratic.twist_ne
#print axioms Liu1912.Quadratic.twist_ne

#check Liu1912.Quadratic.order_twist
#print axioms Liu1912.Quadratic.order_twist

#check Liu1912.Quadratic.sigma
#print axioms Liu1912.Quadratic.sigma

#check Liu1912.Quadratic.ord
#print axioms Liu1912.Quadratic.ord

#check Liu1912.Quadratic.u
#print axioms Liu1912.Quadratic.u

#check Liu1912.Quadratic.disc
#print axioms Liu1912.Quadratic.disc

#check Liu1912.Quadratic.sigma_u
#print axioms Liu1912.Quadratic.sigma_u

#check Liu1912.Quadratic.norm_u
#print axioms Liu1912.Quadratic.norm_u

#check Liu1912.Quadratic.even_fixed
#print axioms Liu1912.Quadratic.even_fixed

#check Liu1912.Quadratic.norm_minimal
#print axioms Liu1912.Quadratic.norm_minimal

#check Liu1912.Quadratic.divisor
#print axioms Liu1912.Quadratic.divisor

#check Liu1912.D4.ramified
#print axioms Liu1912.D4.ramified

#check Liu1912.E6.ramified
#print axioms Liu1912.E6.ramified

#check Liu1912.Quadratic.twistEquiv
#print axioms Liu1912.Quadratic.twistEquiv

#check Liu1912.Quadratic.doubleIndex
#print axioms Liu1912.Quadratic.doubleIndex

#check Liu1912.Quadratic.baseChange
#print axioms Liu1912.Quadratic.baseChange

#check Liu1912.Quadratic.baseChange_injective
#print axioms Liu1912.Quadratic.baseChange_injective

#check Liu1912.Quadratic.baseChange_C
#print axioms Liu1912.Quadratic.baseChange_C

#check Liu1912.Quadratic.baseChange_u
#print axioms Liu1912.Quadratic.baseChange_u

#check Liu1912.Quadratic.baseChange_coeff
#print axioms Liu1912.Quadratic.baseChange_coeff

#check Liu1912.Quadratic.baseChange_coeff_of_not_even
#print axioms Liu1912.Quadratic.baseChange_coeff_of_not_even

#check Liu1912.Quadratic.order_baseChange
#print axioms Liu1912.Quadratic.order_baseChange

#check Liu1912.Quadratic.evenPart
#print axioms Liu1912.Quadratic.evenPart

#check Liu1912.Quadratic.fixed_iff
#print axioms Liu1912.Quadratic.fixed_iff

#check Liu1912.Quadratic.fixed_field
#print axioms Liu1912.Quadratic.fixed_field

#check Liu1912.evaluate
#print axioms Liu1912.evaluate

#check Liu1912.char_ext
#print axioms Liu1912.char_ext

#check Liu1912.act_eval
#print axioms Liu1912.act_eval

#check Liu1912.Frame
#print axioms Liu1912.Frame

#check Liu1912.Frame.conjugate
#print axioms Liu1912.Frame.conjugate

#check Liu1912.Frame.expand
#print axioms Liu1912.Frame.expand

#check Liu1912.Frame.perm_dual
#print axioms Liu1912.Frame.perm_dual

#check Liu1912.Frame.total
#print axioms Liu1912.Frame.total

#check Liu1912.Frame.total_eq
#print axioms Liu1912.Frame.total_eq

#check Liu1912.Frame.lin
#print axioms Liu1912.Frame.lin

#check Liu1912.Frame.dualRow
#print axioms Liu1912.Frame.dualRow

#check Liu1912.Frame.dual_eval
#print axioms Liu1912.Frame.dual_eval

#check Liu1912.Frame.certify
#print axioms Liu1912.Frame.certify

#check Liu1912.Frame.D4Letters
#print axioms Liu1912.Frame.D4Letters

#check Liu1912.Frame.D4Rows
#print axioms Liu1912.Frame.D4Rows

#check Liu1912.Frame.D4Swap
#print axioms Liu1912.Frame.D4Swap

#check Liu1912.Frame.D4Frame
#print axioms Liu1912.Frame.D4Frame

#check Liu1912.Frame.E6Letters
#print axioms Liu1912.Frame.E6Letters

#check Liu1912.Frame.E6Rows
#print axioms Liu1912.Frame.E6Rows

#check Liu1912.Frame.E6Swap
#print axioms Liu1912.Frame.E6Swap

#check Liu1912.Frame.E6Frame
#print axioms Liu1912.Frame.E6Frame

#check Liu1912.Frame.all
#print axioms Liu1912.Frame.all

#check Liu1912.Frame.project
#print axioms Liu1912.Frame.project

#check Liu1912.Frame.project_act
#print axioms Liu1912.Frame.project_act

#check Liu1912.Frame.reproduce
#print axioms Liu1912.Frame.reproduce

#check Liu1912.Frame.sectionMap
#print axioms Liu1912.Frame.sectionMap

#check Liu1912.Frame.section_equivariant
#print axioms Liu1912.Frame.section_equivariant

#check Liu1912.Frame.section_product
#print axioms Liu1912.Frame.section_product

#check Liu1912.Branch.psi_surjective
#print axioms Liu1912.Branch.psi_surjective

#check Liu1912.D4.surjective
#print axioms Liu1912.D4.surjective

#check Liu1912.E6.surjective
#print axioms Liu1912.E6.surjective

#check Liu1912.Quadratic.K
#print axioms Liu1912.Quadratic.K

#check Liu1912.Quadratic.fixed_base
#print axioms Liu1912.Quadratic.fixed_base

#check Liu1912.Quadratic.involution
#print axioms Liu1912.Quadratic.involution

#check Liu1912.Quadratic.Split
#print axioms Liu1912.Quadratic.Split

#check Liu1912.Quadratic.tau
#print axioms Liu1912.Quadratic.tau

#check Liu1912.Quadratic.tau_pure
#print axioms Liu1912.Quadratic.tau_pure

#check Liu1912.Quadratic.extend
#print axioms Liu1912.Quadratic.extend

#check Liu1912.Quadratic.extend_pure
#print axioms Liu1912.Quadratic.extend_pure

#check Liu1912.Quadratic.extend_injective
#print axioms Liu1912.Quadratic.extend_injective

#check Liu1912.Quadratic.extend_fixed
#print axioms Liu1912.Quadratic.extend_fixed

#check Liu1912.Quadratic.restrict
#print axioms Liu1912.Quadratic.restrict

#check Liu1912.Quadratic.extend_restrict
#print axioms Liu1912.Quadratic.extend_restrict

#check Liu1912.Quadratic.mon
#print axioms Liu1912.Quadratic.mon

#check Liu1912.Quadratic.Chart
#print axioms Liu1912.Quadratic.Chart

#check Liu1912.Quadratic.Chart.eval
#print axioms Liu1912.Quadratic.Chart.eval

#check Liu1912.Quadratic.Chart.eval_val
#print axioms Liu1912.Quadratic.Chart.eval_val

#check Liu1912.Quadratic.Chart.point
#print axioms Liu1912.Quadratic.Chart.point

#check Liu1912.Quadratic.Chart.point_mon
#print axioms Liu1912.Quadratic.Chart.point_mon

#check Liu1912.Quadratic.Chart.eval_point
#print axioms Liu1912.Quadratic.Chart.eval_point

#check Liu1912.Quadratic.Chart.ext_mon
#print axioms Liu1912.Quadratic.Chart.ext_mon

#check Liu1912.Quadratic.Chart.point_eval
#print axioms Liu1912.Quadratic.Chart.point_eval

#check Liu1912.Quadratic.Chart.conjugate
#print axioms Liu1912.Quadratic.Chart.conjugate

#check Liu1912.Quadratic.Chart.point_fixed
#print axioms Liu1912.Quadratic.Chart.point_fixed

#check Liu1912.Quadratic.Chart.rational
#print axioms Liu1912.Quadratic.Chart.rational

#check Liu1912.AffineTorus
#print axioms Liu1912.AffineTorus

#check Liu1912.AffineTorus.identify
#print axioms Liu1912.AffineTorus.identify

#check Liu1912.AffineTorus.integral
#print axioms Liu1912.AffineTorus.integral

#check Liu1912.AffineTorus.integral_iff
#print axioms Liu1912.AffineTorus.integral_iff

#check Liu1912.AffineTorus.integral_image
#print axioms Liu1912.AffineTorus.integral_image

#check Liu1912.AffineTorus.quotient
#print axioms Liu1912.AffineTorus.quotient

#check Liu1912.AffineTorus.quotient_mk
#print axioms Liu1912.AffineTorus.quotient_mk

#check Liu1912.pull
#print axioms Liu1912.pull

#check Liu1912.natural
#print axioms Liu1912.natural

#check Liu1912.exponents
#print axioms Liu1912.exponents

#check Liu1912.Source
#print axioms Liu1912.Source

#check Liu1912.Source.tuple
#print axioms Liu1912.Source.tuple

#check Liu1912.Source.equivariant
#print axioms Liu1912.Source.equivariant

#check Liu1912.Source.all_tuples
#print axioms Liu1912.Source.all_tuples

#check Liu1912.Transfer
#print axioms Liu1912.Transfer

#check Liu1912.Transfer.onPoints
#print axioms Liu1912.Transfer.onPoints

#check Liu1912.Transfer.product_formula
#print axioms Liu1912.Transfer.product_formula

#check Liu1912.Transfer.point_surjective
#print axioms Liu1912.Transfer.point_surjective

#check Liu1912.Transfer.Induces
#print axioms Liu1912.Transfer.Induces

#check Liu1912.Transfer.exists_unique
#print axioms Liu1912.Transfer.exists_unique

#check Liu1912.Transfer.exactness
#print axioms Liu1912.Transfer.exactness

#check Liu1912.Transfer.Result
#print axioms Liu1912.Transfer.Result

#check Liu1912.Transfer.assemble
#print axioms Liu1912.Transfer.assemble

#check Liu1912.D4.local_result
#print axioms Liu1912.D4.local_result

#check Liu1912.E6.local_result
#print axioms Liu1912.E6.local_result

#check Liu1912.Unramified.Torus
#print axioms Liu1912.Unramified.Torus

#check Liu1912.Unramified.orders
#print axioms Liu1912.Unramified.orders

#check Liu1912.Unramified.Q
#print axioms Liu1912.Unramified.Q

#check Liu1912.Unramified.product
#print axioms Liu1912.Unramified.product

#check Liu1912.Unramified.section_product
#print axioms Liu1912.Unramified.section_product

#check Liu1912.Unramified.representative
#print axioms Liu1912.Unramified.representative

#check Liu1912.Unramified.psi
#print axioms Liu1912.Unramified.psi

#check Liu1912.Unramified.valuation
#print axioms Liu1912.Unramified.valuation

#check Liu1912.Unramified.kernel
#print axioms Liu1912.Unramified.kernel

#check Liu1912.Unramified.descent
#print axioms Liu1912.Unramified.descent

#check Liu1912.Unramified.surjective
#print axioms Liu1912.Unramified.surjective

#check Liu1912.Unramified.d4
#print axioms Liu1912.Unramified.d4

#check Liu1912.Unramified.e6
#print axioms Liu1912.Unramified.e6

#check Liu1912.Fibre.Point
#print axioms Liu1912.Fibre.Point

#check Liu1912.Fibre.label
#print axioms Liu1912.Fibre.label

#check Liu1912.Fibre.label_smul
#print axioms Liu1912.Fibre.label_smul

#check Liu1912.Fibre.label_eq
#print axioms Liu1912.Fibre.label_eq

#check Liu1912.Fibre.push
#print axioms Liu1912.Fibre.push

#check Liu1912.Fibre.degree_push
#print axioms Liu1912.Fibre.degree_push

#check Liu1912.Fibre.transport
#print axioms Liu1912.Fibre.transport

#check Liu1912.Fibre.map_coeff
#print axioms Liu1912.Fibre.map_coeff

#check Liu1912.Fibre.push_coeff
#print axioms Liu1912.Fibre.push_coeff

#check Liu1912.Fibre.label_surjective
#print axioms Liu1912.Fibre.label_surjective

#check Liu1912.Fibre.push_surjective
#print axioms Liu1912.Fibre.push_surjective

#check Liu1912.Fibre.orbitEquiv
#print axioms Liu1912.Fibre.orbitEquiv

#check Liu1912.Fibre.orbitEquiv_mk
#print axioms Liu1912.Fibre.orbitEquiv_mk

#check Liu1912.Fibre.unramifiedEquiv
#print axioms Liu1912.Fibre.unramifiedEquiv

#check Liu1912.Fibre.unramified_label
#print axioms Liu1912.Fibre.unramified_label

#check Liu1912.Fibre.unramified_push
#print axioms Liu1912.Fibre.unramified_push

#check Liu1912.Fibre.branch_label_eq
#print axioms Liu1912.Fibre.branch_label_eq

#check Liu1912.Fibre.branchEquiv
#print axioms Liu1912.Fibre.branchEquiv

#check Liu1912.Fibre.branch_label
#print axioms Liu1912.Fibre.branch_label

#check Liu1912.Fibre.branch_push
#print axioms Liu1912.Fibre.branch_push

#check Liu1912.Fibre.Affine.diagonal
#print axioms Liu1912.Fibre.Affine.diagonal

#check Liu1912.Fibre.Affine.diagonal_smul
#print axioms Liu1912.Fibre.Affine.diagonal_smul

#check Liu1912.Fibre.Affine.diagonal_comm
#print axioms Liu1912.Fibre.Affine.diagonal_comm

#check Liu1912.Fibre.Affine.invariant
#print axioms Liu1912.Fibre.Affine.invariant

#check Liu1912.Fibre.Affine.projection
#print axioms Liu1912.Fibre.Affine.projection

#check Liu1912.Fibre.Affine.projection_smul
#print axioms Liu1912.Fibre.Affine.projection_smul

#check Liu1912.Fibre.Affine.component
#print axioms Liu1912.Fibre.Affine.component

#check Liu1912.Fibre.Affine.component_injective
#print axioms Liu1912.Fibre.Affine.component_injective

#check Liu1912.Fibre.Affine.component_smul
#print axioms Liu1912.Fibre.Affine.component_smul

#check Liu1912.Fibre.Affine.image
#print axioms Liu1912.Fibre.Affine.image

#check Liu1912.Fibre.Affine.image_under
#print axioms Liu1912.Fibre.Affine.image_under

#check Liu1912.Fibre.Affine.divisor
#print axioms Liu1912.Fibre.Affine.divisor

#check Liu1912.Fibre.Affine.degree_divisor
#print axioms Liu1912.Fibre.Affine.degree_divisor

#check Liu1912.Fibre.Affine.divisor_coeff
#print axioms Liu1912.Fibre.Affine.divisor_coeff

#check Liu1912.Fibre.Affine.image_eq
#print axioms Liu1912.Fibre.Affine.image_eq

#check Liu1912.Fibre.Affine.image_surjective
#print axioms Liu1912.Fibre.Affine.image_surjective

#check Liu1912.Fibre.Affine.pointEquiv
#print axioms Liu1912.Fibre.Affine.pointEquiv

#check Liu1912.Fibre.Affine.pointEquiv_label
#print axioms Liu1912.Fibre.Affine.pointEquiv_label

#check Liu1912.Fibre.Affine.divisor_eq
#print axioms Liu1912.Fibre.Affine.divisor_eq

#check Liu1912.Fibre.Affine.divisor_transport
#print axioms Liu1912.Fibre.Affine.divisor_transport

#check Liu1912.Fibre.Affine.isMaximal
#print axioms Liu1912.Fibre.Affine.isMaximal

#check Liu1912.Fibre.Affine.fibreEquiv
#print axioms Liu1912.Fibre.Affine.fibreEquiv

#check Liu1912.Fibre.Affine.fibreEquiv_mk
#print axioms Liu1912.Fibre.Affine.fibreEquiv_mk

#check Liu1912.Fibre.Affine.divisor_surjective
#print axioms Liu1912.Fibre.Affine.divisor_surjective

#check Liu1912.Fibre.Affine.unramified_divisor
#print axioms Liu1912.Fibre.Affine.unramified_divisor

#check Liu1912.Fibre.Affine.branch_divisor
#print axioms Liu1912.Fibre.Affine.branch_divisor

#check Liu1912.Fibre.Affine.projection_injective
#print axioms Liu1912.Fibre.Affine.projection_injective

#check Liu1912.Quadratic.O
#print axioms Liu1912.Quadratic.O

#check Liu1912.Quadratic.discBaseChange
#print axioms Liu1912.Quadratic.discBaseChange

#check Liu1912.Quadratic.discBaseChange_X
#print axioms Liu1912.Quadratic.discBaseChange_X

#check Liu1912.Quadratic.discBaseChange_C
#print axioms Liu1912.Quadratic.discBaseChange_C

#check Liu1912.Quadratic.rescale_twice
#print axioms Liu1912.Quadratic.rescale_twice

#check Liu1912.Quadratic.discTwist
#print axioms Liu1912.Quadratic.discTwist

#check Liu1912.Quadratic.discTwist_twice
#print axioms Liu1912.Quadratic.discTwist_twice

#check Liu1912.Quadratic.discTwist_X
#print axioms Liu1912.Quadratic.discTwist_X

#check Liu1912.Quadratic.coe_discTwist
#print axioms Liu1912.Quadratic.coe_discTwist

#check Liu1912.Quadratic.coe_discBaseChange
#print axioms Liu1912.Quadratic.coe_discBaseChange

#check Liu1912.Quadratic.discBaseChange_injective
#print axioms Liu1912.Quadratic.discBaseChange_injective

#check Liu1912.Quadratic.order_discBaseChange
#print axioms Liu1912.Quadratic.order_discBaseChange

#check Liu1912.Quadratic.order_coe_nonneg
#print axioms Liu1912.Quadratic.order_coe_nonneg

#check Liu1912.Quadratic.coe_iff_order_nonneg
#print axioms Liu1912.Quadratic.coe_iff_order_nonneg

#check Liu1912.Quadratic.disc_pullback_unique
#print axioms Liu1912.Quadratic.disc_pullback_unique

#check Liu1912.Quadratic.disc_fixed_iff
#print axioms Liu1912.Quadratic.disc_fixed_iff

#check Liu1912.Quadratic.fixed_disc
#print axioms Liu1912.Quadratic.fixed_disc

#check Liu1912.Quadratic.fixedDiscEquiv
#print axioms Liu1912.Quadratic.fixedDiscEquiv

#check Liu1912.Quadratic.fixedDiscEquiv_apply
#print axioms Liu1912.Quadratic.fixedDiscEquiv_apply

#check Liu1912.Quadratic.discBaseChange_integral
#print axioms Liu1912.Quadratic.discBaseChange_integral

#check Liu1912.Quadratic.disc_normalization
#print axioms Liu1912.Quadratic.disc_normalization

#check Liu1912.Quadratic.integral_iff_pullback_regular
#print axioms Liu1912.Quadratic.integral_iff_pullback_regular

#check Liu1912.Quadratic.order_coe_of_unit
#print axioms Liu1912.Quadratic.order_coe_of_unit

#check Liu1912.Quadratic.disc_unit_iff
#print axioms Liu1912.Quadratic.disc_unit_iff

#check Liu1912.Quadratic.order_coe_parameter
#print axioms Liu1912.Quadratic.order_coe_parameter

#check Liu1912.Quadratic.parameter_orders
#print axioms Liu1912.Quadratic.parameter_orders

#check Liu1912.Quadratic.disc_hom_ext
#print axioms Liu1912.Quadratic.disc_hom_ext

#check Liu1912.Quadratic.discBaseChange_unique
#print axioms Liu1912.Quadratic.discBaseChange_unique

#check Liu1912.Quadratic.disc_coordinate
#print axioms Liu1912.Quadratic.disc_coordinate

#check Liu1912.Quadratic.discTwist_C
#print axioms Liu1912.Quadratic.discTwist_C

#check Liu1912.Quadratic.discTwist_ne_refl
#print axioms Liu1912.Quadratic.discTwist_ne_refl

#check Liu1912.Quadratic.linearize_disc
#print axioms Liu1912.Quadratic.linearize_disc

#check Liu1912.Quadratic.invariants_in_coordinate
#print axioms Liu1912.Quadratic.invariants_in_coordinate

#check Liu1912.Quadratic.discLift
#print axioms Liu1912.Quadratic.discLift

#check Liu1912.Quadratic.discLift_coe
#print axioms Liu1912.Quadratic.discLift_coe

#check Liu1912.Quadratic.linearize_laurent
#print axioms Liu1912.Quadratic.linearize_laurent

#check Liu1912.Quadratic.order_coe_equiv
#print axioms Liu1912.Quadratic.order_coe_equiv

#check Liu1912.Quadratic.order_discLift
#print axioms Liu1912.Quadratic.order_discLift

#check Liu1912.LocalFactors.contains_fixed
#print axioms Liu1912.LocalFactors.contains_fixed

#check Liu1912.LocalFactors.fixed_image
#print axioms Liu1912.LocalFactors.fixed_image

#check Liu1912.LocalFactors.moved_image
#print axioms Liu1912.LocalFactors.moved_image

#check Liu1912.LocalFactors.Order
#print axioms Liu1912.LocalFactors.Order

#check Liu1912.LocalFactors.scales
#print axioms Liu1912.LocalFactors.scales

#check Liu1912.LocalFactors.pull
#print axioms Liu1912.LocalFactors.pull

#check Liu1912.LocalFactors.hits
#print axioms Liu1912.LocalFactors.hits

#check Liu1912.LocalFactors.Regular
#print axioms Liu1912.LocalFactors.Regular

#check Liu1912.LocalFactors.fixed_order
#print axioms Liu1912.LocalFactors.fixed_order

#check Liu1912.LocalFactors.moved_order
#print axioms Liu1912.LocalFactors.moved_order

#check Liu1912.LocalFactors.component
#print axioms Liu1912.LocalFactors.component

#check Liu1912.LocalFactors.divisorOn
#print axioms Liu1912.LocalFactors.divisorOn

#check Liu1912.LocalFactors.coeff
#print axioms Liu1912.LocalFactors.coeff

#check Liu1912.LocalFactors.divisor_onto
#print axioms Liu1912.LocalFactors.divisor_onto

#check Liu1912.LocalFactors.evalAt
#print axioms Liu1912.LocalFactors.evalAt

#check Liu1912.LocalFactors.Cover
#print axioms Liu1912.LocalFactors.Cover

#check Liu1912.LocalFactors.Cover.place
#print axioms Liu1912.LocalFactors.Cover.place

#check Liu1912.LocalFactors.Cover.projection
#print axioms Liu1912.LocalFactors.Cover.projection

#check Liu1912.LocalFactors.Cover.fixed
#print axioms Liu1912.LocalFactors.Cover.fixed

#check Liu1912.LocalFactors.Cover.moved
#print axioms Liu1912.LocalFactors.Cover.moved

#check Liu1912.LocalFactors.Cover.images
#print axioms Liu1912.LocalFactors.Cover.images

#check Liu1912.LocalFactors.Cover.tuple
#print axioms Liu1912.LocalFactors.Cover.tuple

#check Liu1912.LocalFactors.Cover.equivariant
#print axioms Liu1912.LocalFactors.Cover.equivariant

#check Liu1912.LocalFactors.Cover.div
#print axioms Liu1912.LocalFactors.Cover.div

#check Liu1912.LocalFactors.Cover.pull_order
#print axioms Liu1912.LocalFactors.Cover.pull_order

#check Liu1912.LocalFactors.Cover.descent
#print axioms Liu1912.LocalFactors.Cover.descent

#check Liu1912.LocalFactors.baseDisc
#print axioms Liu1912.LocalFactors.baseDisc

#check Liu1912.LocalFactors.IntegralOrder
#print axioms Liu1912.LocalFactors.IntegralOrder

#check Liu1912.LocalFactors.regular_of_integral
#print axioms Liu1912.LocalFactors.regular_of_integral

#check Liu1912.LocalFactors.factorField
#print axioms Liu1912.LocalFactors.factorField

#check Liu1912.LocalFactors.Vanishes
#print axioms Liu1912.LocalFactors.Vanishes

#check Liu1912.LocalFactors.upstairs
#print axioms Liu1912.LocalFactors.upstairs

#check Liu1912.LocalFactors.positive
#print axioms Liu1912.LocalFactors.positive

#check Liu1912.Nonbranch.factorEquiv
#print axioms Liu1912.Nonbranch.factorEquiv

#check Liu1912.Nonbranch.factorEquiv_symm
#print axioms Liu1912.Nonbranch.factorEquiv_symm

#check Liu1912.Nonbranch.fromDisc
#print axioms Liu1912.Nonbranch.fromDisc

#check Liu1912.Nonbranch.integral_iff
#print axioms Liu1912.Nonbranch.integral_iff

#check Liu1912.Nonbranch.pull
#print axioms Liu1912.Nonbranch.pull

#check Liu1912.Nonbranch.splitOrder
#print axioms Liu1912.Nonbranch.splitOrder

#check Liu1912.Nonbranch.IntegralOrder
#print axioms Liu1912.Nonbranch.IntegralOrder

#check Liu1912.Nonbranch.splitOrder_integral
#print axioms Liu1912.Nonbranch.splitOrder_integral

#check Liu1912.Nonbranch.pull_order
#print axioms Liu1912.Nonbranch.pull_order

#check Liu1912.Nonbranch.points
#print axioms Liu1912.Nonbranch.points

#check Liu1912.Nonbranch.projection
#print axioms Liu1912.Nonbranch.projection

#check Liu1912.Nonbranch.evaluation
#print axioms Liu1912.Nonbranch.evaluation

#check Liu1912.Nonbranch.sheet
#print axioms Liu1912.Nonbranch.sheet

#check Liu1912.Nonbranch.project
#print axioms Liu1912.Nonbranch.project

#check Liu1912.Nonbranch.project_eq
#print axioms Liu1912.Nonbranch.project_eq

#check Liu1912.Nonbranch.project_bijective
#print axioms Liu1912.Nonbranch.project_bijective

#check Liu1912.Nonbranch.div
#print axioms Liu1912.Nonbranch.div

#check Liu1912.Nonbranch.all_divisors
#print axioms Liu1912.Nonbranch.all_divisors

#check Liu1912.Nonbranch.project_order
#print axioms Liu1912.Nonbranch.project_order

#check Liu1912.Nonbranch.divisor_eq
#print axioms Liu1912.Nonbranch.divisor_eq

#check Liu1912.Nonbranch.descent
#print axioms Liu1912.Nonbranch.descent

#check Liu1912.Nonbranch.product_surjective
#print axioms Liu1912.Nonbranch.product_surjective

#check Liu1912.Nonbranch.unique
#print axioms Liu1912.Nonbranch.unique

#check Liu1912.LocalFactors.Cover.moved_parameter
#print axioms Liu1912.LocalFactors.Cover.moved_parameter

#check Liu1912.LocalFactors.Cover.expand
#print axioms Liu1912.LocalFactors.Cover.expand

#check Liu1912.LocalFactors.Cover.tensor_expand
#print axioms Liu1912.LocalFactors.Cover.tensor_expand

#check Liu1912.LocalFactors.Cover.interpolate
#print axioms Liu1912.LocalFactors.Cover.interpolate

#check Liu1912.LocalFactors.Cover.evaluate
#print axioms Liu1912.LocalFactors.Cover.evaluate

#check Liu1912.LocalFactors.Cover.evaluate_tmul
#print axioms Liu1912.LocalFactors.Cover.evaluate_tmul

#check Liu1912.LocalFactors.Cover.evaluate_surjective
#print axioms Liu1912.LocalFactors.Cover.evaluate_surjective

#check Liu1912.LocalFactors.Cover.projection_zero
#print axioms Liu1912.LocalFactors.Cover.projection_zero

#check Liu1912.LocalFactors.Cover.evaluate_injective
#print axioms Liu1912.LocalFactors.Cover.evaluate_injective

#check Liu1912.LocalFactors.Cover.split
#print axioms Liu1912.LocalFactors.Cover.split

#check Liu1912.LocalFactors.Cover.split_tmul
#print axioms Liu1912.LocalFactors.Cover.split_tmul

#check Liu1912.Weil
#print axioms Liu1912.Weil

#check Liu1912.Weil.specialize
#print axioms Liu1912.Weil.specialize

#check Liu1912.Weil.points
#print axioms Liu1912.Weil.points

#check Liu1912.Weil.coordinate
#print axioms Liu1912.Weil.coordinate

#check Liu1912.Weil.evaluation
#print axioms Liu1912.Weil.evaluation

#check Liu1912.LocalFactors.Cover.project
#print axioms Liu1912.LocalFactors.Cover.project

#check Liu1912.LocalFactors.Cover.project_eq
#print axioms Liu1912.LocalFactors.Cover.project_eq

#check Liu1912.LocalFactors.Cover.project_order
#print axioms Liu1912.LocalFactors.Cover.project_order

#check Liu1912.LocalFactors.Cover.all_divisors
#print axioms Liu1912.LocalFactors.Cover.all_divisors

#check Liu1912.LocalFactors.Cover.Standard
#print axioms Liu1912.LocalFactors.Cover.Standard

#check Liu1912.LocalFactors.Cover.standard_tuple
#print axioms Liu1912.LocalFactors.Cover.standard_tuple

#check Liu1912.LocalFactors.Cover.induced
#print axioms Liu1912.LocalFactors.Cover.induced

#check Liu1912.Weil.sheet
#print axioms Liu1912.Weil.sheet

#check Liu1912.Weil.distribute
#print axioms Liu1912.Weil.distribute

#check Liu1912.Weil.distribute_tmul
#print axioms Liu1912.Weil.distribute_tmul

#check Liu1912.Weil.expand
#print axioms Liu1912.Weil.expand

#check Liu1912.Weil.extendEquiv
#print axioms Liu1912.Weil.extendEquiv

#check Liu1912.Weil.evalUnits
#print axioms Liu1912.Weil.evalUnits

#check Liu1912.Weil.eval_bijective
#print axioms Liu1912.Weil.eval_bijective

#check Liu1912.Weil.LaurentRing
#print axioms Liu1912.Weil.LaurentRing

#check Liu1912.Weil.variablesOf
#print axioms Liu1912.Weil.variablesOf

#check Liu1912.Weil.liftUnits
#print axioms Liu1912.Weil.liftUnits

#check Liu1912.Weil.liftUnits_of
#print axioms Liu1912.Weil.liftUnits_of

#check Liu1912.Weil.onWords
#print axioms Liu1912.Weil.onWords

#check Liu1912.Weil.words_ext
#print axioms Liu1912.Weil.words_ext

#check Liu1912.Weil.coordinates
#print axioms Liu1912.Weil.coordinates

#check Liu1912.Weil.is_chart
#print axioms Liu1912.Weil.is_chart

#check Liu1912.LocalFactors.Cover.sheet_projection
#print axioms Liu1912.LocalFactors.Cover.sheet_projection

#check Liu1912.LocalFactors.Cover.coordinate_action
#print axioms Liu1912.LocalFactors.Cover.coordinate_action

#check Liu1912.LocalFactors.Cover.extend_action
#print axioms Liu1912.LocalFactors.Cover.extend_action

#check Liu1912.LocalFactors.Cover.canonical
#print axioms Liu1912.LocalFactors.Cover.canonical

#check Liu1912.LocalFactors.Cover.source
#print axioms Liu1912.LocalFactors.Cover.source

#check Liu1912.LocalFactors.Cover.normalized
#print axioms Liu1912.LocalFactors.Cover.normalized

#check Liu1912.LocalFactors.Cover.representative
#print axioms Liu1912.LocalFactors.Cover.representative

#check Liu1912.LocalFactors.Cover.no_shift
#print axioms Liu1912.LocalFactors.Cover.no_shift

#check Liu1912.LocalFactors.Cover.source_order
#print axioms Liu1912.LocalFactors.Cover.source_order

#check Liu1912.LocalFactors.Cover.source_induced
#print axioms Liu1912.LocalFactors.Cover.source_induced

#check Liu1912.Fibre.Affine.labels
#print axioms Liu1912.Fibre.Affine.labels

#check Liu1912.Fibre.Affine.labels_proj
#print axioms Liu1912.Fibre.Affine.labels_proj

#check Liu1912.Fibre.Affine.puncture
#print axioms Liu1912.Fibre.Affine.puncture

#check Liu1912.Fibre.Affine.puncture_pure
#print axioms Liu1912.Fibre.Affine.puncture_pure

#check Liu1912.Fibre.Affine.puncture_action
#print axioms Liu1912.Fibre.Affine.puncture_action

#check Liu1912.Fibre.Affine.factor_label
#print axioms Liu1912.Fibre.Affine.factor_label

#check Liu1912.Fibre.Affine.puncture_injective
#print axioms Liu1912.Fibre.Affine.puncture_injective

#check Liu1912.Fibre.Affine.unique_fixed
#print axioms Liu1912.Fibre.Affine.unique_fixed

#check Liu1912.Fibre.Affine.reflection_moves
#print axioms Liu1912.Fibre.Affine.reflection_moves

#check Liu1912.Fibre.Affine.inertia_action
#print axioms Liu1912.Fibre.Affine.inertia_action

#check Liu1912.Fibre.Affine.from_quotient
#print axioms Liu1912.Fibre.Affine.from_quotient

#check Liu1912.Fibre.Affine.ramified_source
#print axioms Liu1912.Fibre.Affine.ramified_source

#check Liu1912.Fibre.Affine.UnramifiedSource.positive
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.positive

#check Liu1912.Fibre.Affine.UnramifiedSource.labels
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.labels

#check Liu1912.Fibre.Affine.UnramifiedSource.labels_apply
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.labels_apply

#check Liu1912.Fibre.Affine.UnramifiedSource.puncture
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.puncture

#check Liu1912.Fibre.Affine.UnramifiedSource.puncture_pure
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.puncture_pure

#check Liu1912.Fibre.Affine.UnramifiedSource.factor_label
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.factor_label

#check Liu1912.Fibre.Affine.UnramifiedSource.from_quotient
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.from_quotient

#check Liu1912.Fibre.Affine.UnramifiedSource.sheet_affine
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.sheet_affine

#check Liu1912.Fibre.Affine.UnramifiedSource.project
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.project

#check Liu1912.Fibre.Affine.UnramifiedSource.project_affine
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.project_affine

#check Liu1912.Fibre.Affine.UnramifiedSource.project_bijective
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.project_bijective

#check Liu1912.Fibre.Affine.UnramifiedSource.project_order
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.project_order

#check Liu1912.Fibre.Affine.UnramifiedSource.project_order_prime
#print axioms Liu1912.Fibre.Affine.UnramifiedSource.project_order_prime

#check Liu1912.Punctured.localize
#print axioms Liu1912.Punctured.localize

#check Liu1912.Punctured.localize_one
#print axioms Liu1912.Punctured.localize_one

#check Liu1912.Punctured.product
#print axioms Liu1912.Punctured.product

#check Liu1912.Punctured.product_one
#print axioms Liu1912.Punctured.product_one

#check Liu1912.CompletionCRT.compatible
#print axioms Liu1912.CompletionCRT.compatible

#check Liu1912.CompletionCRT.project
#print axioms Liu1912.CompletionCRT.project

#check Liu1912.CompletionCRT.project_mk
#print axioms Liu1912.CompletionCRT.project_mk

#check Liu1912.CompletionCRT.project_algebraMap
#print axioms Liu1912.CompletionCRT.project_algebraMap

#check Liu1912.CompletionCRT.pow_eq
#print axioms Liu1912.CompletionCRT.pow_eq

#check Liu1912.CompletionCRT.le_factor
#print axioms Liu1912.CompletionCRT.le_factor

#check Liu1912.CompletionCRT.eval_project
#print axioms Liu1912.CompletionCRT.eval_project

#check Liu1912.CompletionCRT.bijective
#print axioms Liu1912.CompletionCRT.bijective

#check Liu1912.CompletionCRT.equiv
#print axioms Liu1912.CompletionCRT.equiv

#check Liu1912.CompletionCRT.equiv_apply
#print axioms Liu1912.CompletionCRT.equiv_apply

#check Liu1912.CompletionCRT.equiv_algebraMap
#print axioms Liu1912.CompletionCRT.equiv_algebraMap

#check Liu1912.CompletionTensor.filtration
#print axioms Liu1912.CompletionTensor.filtration

#check Liu1912.CompletionTensor.cauchy_iff
#print axioms Liu1912.CompletionTensor.cauchy_iff

#check Liu1912.CompletionTensor.sequence
#print axioms Liu1912.CompletionTensor.sequence

#check Liu1912.CompletionTensor.sequence_surjective
#print axioms Liu1912.CompletionTensor.sequence_surjective

#check Liu1912.CompletionTensor.mk_eq
#print axioms Liu1912.CompletionTensor.mk_eq

#check Liu1912.CompletionTensor.comparison
#print axioms Liu1912.CompletionTensor.comparison

#check Liu1912.CompletionTensor.comparison_mk
#print axioms Liu1912.CompletionTensor.comparison_mk

#check Liu1912.CompletionTensor.scaled
#print axioms Liu1912.CompletionTensor.scaled

#check Liu1912.CompletionTensor.baseChange
#print axioms Liu1912.CompletionTensor.baseChange

#check Liu1912.CompletionTensor.baseChange_mk
#print axioms Liu1912.CompletionTensor.baseChange_mk

#check Liu1912.CompletionTensor.baseChange_tmul_mul
#print axioms Liu1912.CompletionTensor.baseChange_tmul_mul

#check Liu1912.CompletionTensor.baseChange_mul
#print axioms Liu1912.CompletionTensor.baseChange_mul

#check Liu1912.CompletionTensor.ringEquiv
#print axioms Liu1912.CompletionTensor.ringEquiv

#check Liu1912.CompletionTensor.ringEquiv_mk_tmul
#print axioms Liu1912.CompletionTensor.ringEquiv_mk_tmul

#check Liu1912.CompletionTensor.ringEquiv_one_tmul
#print axioms Liu1912.CompletionTensor.ringEquiv_one_tmul

#check Liu1912.CompletedFibre.coprime
#print axioms Liu1912.CompletedFibre.coprime

#check Liu1912.CompletedFibre.exponent
#print axioms Liu1912.CompletedFibre.exponent

#check Liu1912.CompletedFibre.factorization
#print axioms Liu1912.CompletedFibre.factorization

#check Liu1912.CompletedFibre.decompose
#print axioms Liu1912.CompletedFibre.decompose

#check Liu1912.CompletedFibre.decompose_apply
#print axioms Liu1912.CompletedFibre.decompose_apply

#check Liu1912.CompletedFibre.completed
#print axioms Liu1912.CompletedFibre.completed

#check Liu1912.CompletedFibre.completed_one_tmul
#print axioms Liu1912.CompletedFibre.completed_one_tmul

#check Liu1912.CompletedFibre.baseMap
#print axioms Liu1912.CompletedFibre.baseMap

#check Liu1912.CompletedFibre.completedAlgebra
#print axioms Liu1912.CompletedFibre.completedAlgebra

#check Liu1912.CompletedFibre.reduction
#print axioms Liu1912.CompletedFibre.reduction

#check Liu1912.CompletedFibre.fibreAlgebra
#print axioms Liu1912.CompletedFibre.fibreAlgebra

#check Liu1912.CompletedFibre.punctured
#print axioms Liu1912.CompletedFibre.punctured

#check Liu1912.CompletedFibre.punctured_one
#print axioms Liu1912.CompletedFibre.punctured_one

#check Liu1912.CompletedFibre.punctured_centre
#print axioms Liu1912.CompletedFibre.punctured_centre

#check Liu1912.Fibre.Affine.conjugate_embedding
#print axioms Liu1912.Fibre.Affine.conjugate_embedding

#check Liu1912.Fibre.Affine.twist_vanishes
#print axioms Liu1912.Fibre.Affine.twist_vanishes

#check Liu1912.Fibre.Affine.inertia_lift
#print axioms Liu1912.Fibre.Affine.inertia_lift

#check Liu1912.CompletedOrder.vanish_disc
#print axioms Liu1912.CompletedOrder.vanish_disc

#check Liu1912.CompletedOrder.residue
#print axioms Liu1912.CompletedOrder.residue

#check Liu1912.CompletedOrder.affine
#print axioms Liu1912.CompletedOrder.affine

#check Liu1912.CompletedOrder.affine_injective
#print axioms Liu1912.CompletedOrder.affine_injective

#check Liu1912.CompletedOrder.affine_centre
#print axioms Liu1912.CompletedOrder.affine_centre

#check Liu1912.CompletedOrder.fieldMap
#print axioms Liu1912.CompletedOrder.fieldMap

#check Liu1912.CompletedOrder.fieldMap_apply
#print axioms Liu1912.CompletedOrder.fieldMap_apply

#check Liu1912.CompletedOrder.onUnits
#print axioms Liu1912.CompletedOrder.onUnits

#check Liu1912.CompletedOrder.normalized
#print axioms Liu1912.CompletedOrder.normalized

#check Liu1912.CompletedOrder.nonnegative
#print axioms Liu1912.CompletedOrder.nonnegative

#check Liu1912.CompletedOrder.vanishes
#print axioms Liu1912.CompletedOrder.vanishes

#check Liu1912.CompletedOrder.centre
#print axioms Liu1912.CompletedOrder.centre

#check Liu1912.CompletedOrder.integral
#print axioms Liu1912.CompletedOrder.integral

#check Liu1912.CompletedOrder.order_unchanged
#print axioms Liu1912.CompletedOrder.order_unchanged

#check Liu1912.Fibre.Affine.discAt
#print axioms Liu1912.Fibre.Affine.discAt

#check Liu1912.Fibre.Affine.upstairsMap
#print axioms Liu1912.Fibre.Affine.upstairsMap

#check Liu1912.Fibre.Affine.completed_ramified
#print axioms Liu1912.Fibre.Affine.completed_ramified

#check Liu1912.Fibre.Affine.completed_unramified
#print axioms Liu1912.Fibre.Affine.completed_unramified

#check Liu1912.FormalMap.powers
#print axioms Liu1912.FormalMap.powers

#check Liu1912.FormalMap.atLevel
#print axioms Liu1912.FormalMap.atLevel

#check Liu1912.FormalMap.atLevel_mk
#print axioms Liu1912.FormalMap.atLevel_mk

#check Liu1912.FormalMap.compatible
#print axioms Liu1912.FormalMap.compatible

#check Liu1912.FormalMap.pull
#print axioms Liu1912.FormalMap.pull

#check Liu1912.FormalMap.pull_eval
#print axioms Liu1912.FormalMap.pull_eval

#check Liu1912.FormalMap.pull_affine
#print axioms Liu1912.FormalMap.pull_affine

#check Liu1912.FormalMap.approx
#print axioms Liu1912.FormalMap.approx

#check Liu1912.FormalMap.unique
#print axioms Liu1912.FormalMap.unique

#check Liu1912.Curve.inertiaDeg_eq_one
#print axioms Liu1912.Curve.inertiaDeg_eq_one

#check Liu1912.Curve.ramificationIdx_eq_card_stabilizer
#print axioms Liu1912.Curve.ramificationIdx_eq_card_stabilizer

#check Liu1912.Curve.ramificationIdx_eq_two
#print axioms Liu1912.Curve.ramificationIdx_eq_two

#check Liu1912.Curve.ramificationIdx_eq_one
#print axioms Liu1912.Curve.ramificationIdx_eq_one

#check Liu1912.CurveDisc.pow_notMem
#print axioms Liu1912.CurveDisc.pow_notMem

#check Liu1912.CurveDisc.residue
#print axioms Liu1912.CurveDisc.residue

#check Liu1912.CurveDisc.next_coeff
#print axioms Liu1912.CurveDisc.next_coeff

#check Liu1912.CurveDisc.nilpotent_ext
#print axioms Liu1912.CurveDisc.nilpotent_ext

#check Liu1912.CurveDisc.reduce
#print axioms Liu1912.CurveDisc.reduce

#check Liu1912.CurveDisc.reduce_X
#print axioms Liu1912.CurveDisc.reduce_X

#check Liu1912.CurveDisc.reduce_C
#print axioms Liu1912.CurveDisc.reduce_C

#check Liu1912.CurveDisc.compatible
#print axioms Liu1912.CurveDisc.compatible

#check Liu1912.CurveDisc.reduce_surjective
#print axioms Liu1912.CurveDisc.reduce_surjective

#check Liu1912.CurveDisc.reduce_eq_zero
#print axioms Liu1912.CurveDisc.reduce_eq_zero

#check Liu1912.CurveDisc.reduce_eq
#print axioms Liu1912.CurveDisc.reduce_eq

#check Liu1912.CurveDisc.lift_bijective
#print axioms Liu1912.CurveDisc.lift_bijective

#check Liu1912.CurveDisc.exists_disc_at
#print axioms Liu1912.CurveDisc.exists_disc_at

#check Liu1912.CurveDisc.exists_disc
#print axioms Liu1912.CurveDisc.exists_disc

#check Liu1912.Curve.unit_root
#print axioms Liu1912.Curve.unit_root

#check Liu1912.Curve.coordinate_of_span
#print axioms Liu1912.Curve.coordinate_of_span

#check Liu1912.Curve.over_square
#print axioms Liu1912.Curve.over_square

#check Liu1912.Curve.chart_choices
#print axioms Liu1912.Curve.chart_choices

#check Liu1912.Curve.chartMap
#print axioms Liu1912.Curve.chartMap

#check Liu1912.Curve.ideal_chart
#print axioms Liu1912.Curve.ideal_chart

#check Liu1912.Curve.off_chart
#print axioms Liu1912.Curve.off_chart

#check Liu1912.Curve.baseMap_apply
#print axioms Liu1912.Curve.baseMap_apply

#check Liu1912.Curve.chart_factor
#print axioms Liu1912.Curve.chart_factor

#check Liu1912.Curve.onCharts
#print axioms Liu1912.Curve.onCharts

#check Liu1912.Curve.onCharts_apply
#print axioms Liu1912.Curve.onCharts_apply

#check Liu1912.Curve.onCharts_span
#print axioms Liu1912.Curve.onCharts_span

#check Liu1912.Curve.ComplexChart
#print axioms Liu1912.Curve.ComplexChart

#check Liu1912.Curve.onCharts_C
#print axioms Liu1912.Curve.onCharts_C

#check Liu1912.Curve.adjust_upstairs
#print axioms Liu1912.Curve.adjust_upstairs

#check Liu1912.Curve.realize_power
#print axioms Liu1912.Curve.realize_power

#check Liu1912.Curve.exists_chart_above
#print axioms Liu1912.Curve.exists_chart_above

#check Liu1912.Curve.ramified_coordinates
#print axioms Liu1912.Curve.ramified_coordinates

#check Liu1912.Curve.unramified_coordinates
#print axioms Liu1912.Curve.unramified_coordinates

#check Liu1912.Curve.prescribe
#print axioms Liu1912.Curve.prescribe

#check Liu1912.Curve.under_le
#print axioms Liu1912.Curve.under_le

#check Liu1912.Curve.baseMap_eq_pull
#print axioms Liu1912.Curve.baseMap_eq_pull

#check Liu1912.Curve.smul_le
#print axioms Liu1912.Curve.smul_le

#check Liu1912.Curve.transport
#print axioms Liu1912.Curve.transport

#check Liu1912.Curve.transport_apply
#print axioms Liu1912.Curve.transport_apply

#check Liu1912.Curve.transport_base
#print axioms Liu1912.Curve.transport_base

#check Liu1912.Curve.inertiaMap
#print axioms Liu1912.Curve.inertiaMap

#check Liu1912.Curve.inertia_affine
#print axioms Liu1912.Curve.inertia_affine

#check Liu1912.Curve.inertia_base
#print axioms Liu1912.Curve.inertia_base

#check Liu1912.Curve.inertia_sign
#print axioms Liu1912.Curve.inertia_sign

#check Liu1912.Curve.square_parameter
#print axioms Liu1912.Curve.square_parameter

#check Liu1912.Curve.unramified_parameter
#print axioms Liu1912.Curve.unramified_parameter

#check Liu1912.Fibre.Affine.fixed_integrallyClosed
#print axioms Liu1912.Fibre.Affine.fixed_integrallyClosed

#check Liu1912.Fibre.Affine.quotient_torsionFree
#print axioms Liu1912.Fibre.Affine.quotient_torsionFree

#check Liu1912.Fibre.Affine.injective_projection
#print axioms Liu1912.Fibre.Affine.injective_projection

#check Liu1912.Fibre.Affine.projection_range
#print axioms Liu1912.Fibre.Affine.projection_range

#check Liu1912.Fibre.Affine.projection_commutes
#print axioms Liu1912.Fibre.Affine.projection_commutes

#check Liu1912.Fibre.Affine.projection_invariant
#print axioms Liu1912.Fibre.Affine.projection_invariant

#check Liu1912.Fibre.Affine.projection_galois
#print axioms Liu1912.Fibre.Affine.projection_galois

#check Liu1912.Fibre.Affine.quotient_finite
#print axioms Liu1912.Fibre.Affine.quotient_finite

#check Liu1912.Fibre.Affine.quotient_finiteType
#print axioms Liu1912.Fibre.Affine.quotient_finiteType

#check Liu1912.Fibre.Affine.quotient_dedekind
#print axioms Liu1912.Fibre.Affine.quotient_dedekind

#check Liu1912.Fibre.Affine.projection_indices
#print axioms Liu1912.Fibre.Affine.projection_indices

#check Liu1912.Fibre.Affine.ramified_indices
#print axioms Liu1912.Fibre.Affine.ramified_indices

#check Liu1912.Fibre.Affine.unramified_indices
#print axioms Liu1912.Fibre.Affine.unramified_indices

#check Liu1912.Curve.evenField
#print axioms Liu1912.Curve.evenField

#check Liu1912.Curve.base_fraction
#print axioms Liu1912.Curve.base_fraction

#check Liu1912.Curve.ramified_fraction
#print axioms Liu1912.Curve.ramified_fraction

#check Liu1912.Curve.unramified_fraction
#print axioms Liu1912.Curve.unramified_fraction

#check Liu1912.Curve.disc_injective
#print axioms Liu1912.Curve.disc_injective

#check Liu1912.Curve.base_injective
#print axioms Liu1912.Curve.base_injective

#check Liu1912.Curve.component_finite
#print axioms Liu1912.Curve.component_finite

#check Liu1912.Curve.LocalField
#print axioms Liu1912.Curve.LocalField

#check Liu1912.Curve.localField
#print axioms Liu1912.Curve.localField

#check Liu1912.Curve.fibres
#print axioms Liu1912.Curve.fibres

#check Liu1912.CurveWeilBase.tensor
#print axioms Liu1912.CurveWeilBase.tensor

#check Liu1912.CurveWeilBase.tensor_tmul
#print axioms Liu1912.CurveWeilBase.tensor_tmul

#check Liu1912.CurveWeilBase.units
#print axioms Liu1912.CurveWeilBase.units

#check Liu1912.CurveWeilBase.change
#print axioms Liu1912.CurveWeilBase.change

#check Liu1912.CurveWeilBase.push
#print axioms Liu1912.CurveWeilBase.push

#check Liu1912.CurveWeilBase.tensor_natural
#print axioms Liu1912.CurveWeilBase.tensor_natural

#check Liu1912.CurveWeilBase.natural
#print axioms Liu1912.CurveWeilBase.natural

#check Liu1912.CurveWeilBase.Model
#print axioms Liu1912.CurveWeilBase.Model

#check Liu1912.CurveWeilBase.Model.extended
#print axioms Liu1912.CurveWeilBase.Model.extended

#check Liu1912.CurveWeilBase.Model.eval
#print axioms Liu1912.CurveWeilBase.Model.eval

#check Liu1912.CurveWeilBase.Model.baseChange
#print axioms Liu1912.CurveWeilBase.Model.baseChange

#check Liu1912.CurveWeilBase.Model.ramified
#print axioms Liu1912.CurveWeilBase.Model.ramified

#check Liu1912.CurveWeilBase.change_comp
#print axioms Liu1912.CurveWeilBase.change_comp

#check Liu1912.CurveWeilBase.entries
#print axioms Liu1912.CurveWeilBase.entries

#check Liu1912.CurveWeilBase.entries_tmul
#print axioms Liu1912.CurveWeilBase.entries_tmul

#check Liu1912.CurveWeilBase.entries_change
#print axioms Liu1912.CurveWeilBase.entries_change

#check Liu1912.CurveWeilBase.generic
#print axioms Liu1912.CurveWeilBase.generic

#check Liu1912.CurveWeilBase.entries_generic
#print axioms Liu1912.CurveWeilBase.entries_generic

#check Liu1912.CurveWeilBase.relations
#print axioms Liu1912.CurveWeilBase.relations

#check Liu1912.CurveWeilBase.relations_le
#print axioms Liu1912.CurveWeilBase.relations_le

#check Liu1912.CurveWeilBase.coordinateRing
#print axioms Liu1912.CurveWeilBase.coordinateRing

#check Liu1912.CurveWeilBase.universal
#print axioms Liu1912.CurveWeilBase.universal

#check Liu1912.CurveWeilBase.universal_injective
#print axioms Liu1912.CurveWeilBase.universal_injective

#check Liu1912.CurveWeilBase.substitute
#print axioms Liu1912.CurveWeilBase.substitute

#check Liu1912.CurveWeilBase.substitute_generic
#print axioms Liu1912.CurveWeilBase.substitute_generic

#check Liu1912.CurveWeilBase.universal_surjective
#print axioms Liu1912.CurveWeilBase.universal_surjective

#check Liu1912.CurveWeilBase.model
#print axioms Liu1912.CurveWeilBase.model

#check Liu1912.CurveWeilBase.exists_weil
#print axioms Liu1912.CurveWeilBase.exists_weil

#check Liu1912.CurveWeil.change
#print axioms Liu1912.CurveWeil.change

#check Liu1912.CurveWeil.push
#print axioms Liu1912.CurveWeil.push

#check Liu1912.CurveWeil.change_comp
#print axioms Liu1912.CurveWeil.change_comp

#check Liu1912.CurveWeil.exists_weil
#print axioms Liu1912.CurveWeil.exists_weil

#check Liu1912.CurveWeil.push_id
#print axioms Liu1912.CurveWeil.push_id

#check Liu1912.CurveWeil.push_comp
#print axioms Liu1912.CurveWeil.push_comp

#check Liu1912.CurveWeil.comparison
#print axioms Liu1912.CurveWeil.comparison

#check Liu1912.CurveWeil.compare_points
#print axioms Liu1912.CurveWeil.compare_points

#check Liu1912.CurveWeil.same_unit
#print axioms Liu1912.CurveWeil.same_unit

#check Liu1912.CurveWeil.commute
#print axioms Liu1912.CurveWeil.commute

#check Liu1912.CurveWeil.compare_coordinate
#print axioms Liu1912.CurveWeil.compare_coordinate

#check Liu1912.CurveWeil.transport
#print axioms Liu1912.CurveWeil.transport

#check Liu1912.CurveWeil.transport_coordinate
#print axioms Liu1912.CurveWeil.transport_coordinate

#check Liu1912.CurveWeil.transport_points
#print axioms Liu1912.CurveWeil.transport_points

#check Liu1912.CurveFormal.pull_base
#print axioms Liu1912.CurveFormal.pull_base

#check Liu1912.CurveFormal.extend_projection
#print axioms Liu1912.CurveFormal.extend_projection

#check Liu1912.CurveFormal.projected
#print axioms Liu1912.CurveFormal.projected

#check Liu1912.CurveFormal.ramified
#print axioms Liu1912.CurveFormal.ramified

#check Liu1912.CurveFormal.unramified
#print axioms Liu1912.CurveFormal.unramified

#check Liu1912.Curve.Model
#print axioms Liu1912.Curve.Model

#check Liu1912.Curve.Model.v
#print axioms Liu1912.Curve.Model.v

#check Liu1912.Curve.Model.units
#print axioms Liu1912.Curve.Model.units

#check Liu1912.Curve.Model.regular
#print axioms Liu1912.Curve.Model.regular

#check Liu1912.Curve.Model.realize
#print axioms Liu1912.Curve.Model.realize

#check Liu1912.Curve.all_charts
#print axioms Liu1912.Curve.all_charts

#check Liu1912.Curve.families
#print axioms Liu1912.Curve.families

#check Liu1912.Curve.model
#print axioms Liu1912.Curve.model

#check Liu1912.Fibre.Affine.onFormalFibre
#print axioms Liu1912.Fibre.Affine.onFormalFibre

#check Liu1912.Fibre.Affine.RamifiedAt
#print axioms Liu1912.Fibre.Affine.RamifiedAt

#check Liu1912.Fibre.Affine.UnramifiedAt
#print axioms Liu1912.Fibre.Affine.UnramifiedAt

#check Liu1912.Fibre.Affine.ramified_model
#print axioms Liu1912.Fibre.Affine.ramified_model

#check Liu1912.Fibre.Affine.unramified_model
#print axioms Liu1912.Fibre.Affine.unramified_model

#check Liu1912.Fibre.Affine.quadraticScalars
#print axioms Liu1912.Fibre.Affine.quadraticScalars

#check Liu1912.Fibre.Affine.splitScalars
#print axioms Liu1912.Fibre.Affine.splitScalars

#check Liu1912.Fibre.Affine.ramified_in_chart
#print axioms Liu1912.Fibre.Affine.ramified_in_chart

#check Liu1912.Fibre.Affine.ramified_comparison
#print axioms Liu1912.Fibre.Affine.ramified_comparison

#check Liu1912.Fibre.Affine.unramified_in_chart
#print axioms Liu1912.Fibre.Affine.unramified_in_chart

#check Liu1912.Fibre.Affine.unramified_comparison
#print axioms Liu1912.Fibre.Affine.unramified_comparison

#check Liu1912.CurveScheme.normal_sections
#print axioms Liu1912.CurveScheme.normal_sections

#check Liu1912.CurveScheme.dimension_sections
#print axioms Liu1912.CurveScheme.dimension_sections

#check Liu1912.CurveScheme.dedekind_sections
#print axioms Liu1912.CurveScheme.dedekind_sections

#check Liu1912.CurveScheme.prime_zero_iff
#print axioms Liu1912.CurveScheme.prime_zero_iff

#check Liu1912.CurveScheme.closed_ne_generic
#print axioms Liu1912.CurveScheme.closed_ne_generic

#check Liu1912.CurveScheme.closed_prime
#print axioms Liu1912.CurveScheme.closed_prime

#check Liu1912.CurveScheme.constants
#print axioms Liu1912.CurveScheme.constants

#check Liu1912.CurveScheme.finiteType_sections
#print axioms Liu1912.CurveScheme.finiteType_sections

#check Liu1912.CurveScheme.constant_pullback
#print axioms Liu1912.CurveScheme.constant_pullback

#check Liu1912.CurveScheme.scalar_tower
#print axioms Liu1912.CurveScheme.scalar_tower

#check Liu1912.CurveScheme.finite_sections
#print axioms Liu1912.CurveScheme.finite_sections

#check Liu1912.CurveScheme.nonempty_preimage
#print axioms Liu1912.CurveScheme.nonempty_preimage

#check Liu1912.CurveScheme.torsionFree_sections
#print axioms Liu1912.CurveScheme.torsionFree_sections

#check Liu1912.CurveScheme.dedekind_above
#print axioms Liu1912.CurveScheme.dedekind_above

#check Liu1912.CurveScheme.localization_le
#print axioms Liu1912.CurveScheme.localization_le

#check Liu1912.CurveScheme.local_eval
#print axioms Liu1912.CurveScheme.local_eval

#check Liu1912.CurveScheme.inverseLevel
#print axioms Liu1912.CurveScheme.inverseLevel

#check Liu1912.CurveScheme.inverseCompatible
#print axioms Liu1912.CurveScheme.inverseCompatible

#check Liu1912.CurveScheme.completionLocalization
#print axioms Liu1912.CurveScheme.completionLocalization

#check Liu1912.CurveScheme.completedAt
#print axioms Liu1912.CurveScheme.completedAt

#check Liu1912.CurveScheme.sectionToStalk
#print axioms Liu1912.CurveScheme.sectionToStalk

#check Liu1912.CurveScheme.sectionToStalk_apply
#print axioms Liu1912.CurveScheme.sectionToStalk_apply

#check Liu1912.CurveScheme.stalkPull
#print axioms Liu1912.CurveScheme.stalkPull

#check Liu1912.CurveScheme.comap_point
#print axioms Liu1912.CurveScheme.comap_point

#check Liu1912.CurveScheme.pull_square
#print axioms Liu1912.CurveScheme.pull_square

#check Liu1912.CurveScheme.primeAbove
#print axioms Liu1912.CurveScheme.primeAbove

#check Liu1912.CurveScheme.primeAbove_bijective
#print axioms Liu1912.CurveScheme.primeAbove_bijective

#check Liu1912.CurveScheme.fibreEquiv
#print axioms Liu1912.CurveScheme.fibreEquiv

#check Liu1912.CurveScheme.fibreEquiv_apply
#print axioms Liu1912.CurveScheme.fibreEquiv_apply

#check Liu1912.CurveScheme.stalk_disc
#print axioms Liu1912.CurveScheme.stalk_disc

#check Liu1912.CurveScheme.stalk_parameters
#print axioms Liu1912.CurveScheme.stalk_parameters

#check Liu1912.CurveScheme.pointPull
#print axioms Liu1912.CurveScheme.pointPull

#check Liu1912.CurveScheme.pointPull_germ
#print axioms Liu1912.CurveScheme.pointPull_germ

#check Liu1912.CurveScheme.generic_image
#print axioms Liu1912.CurveScheme.generic_image

#check Liu1912.CurveScheme.genericPull
#print axioms Liu1912.CurveScheme.genericPull

#check Liu1912.CurveScheme.genericPull_apply
#print axioms Liu1912.CurveScheme.genericPull_apply

#check Liu1912.CurveScheme.deckMap
#print axioms Liu1912.CurveScheme.deckMap

#check Liu1912.CurveScheme.appLE_congr
#print axioms Liu1912.CurveScheme.appLE_congr

#check Liu1912.CurveScheme.id_appLE
#print axioms Liu1912.CurveScheme.id_appLE

#check Liu1912.CurveScheme.deckMap_one
#print axioms Liu1912.CurveScheme.deckMap_one

#check Liu1912.CurveScheme.deckMap_mul
#print axioms Liu1912.CurveScheme.deckMap_mul

#check Liu1912.CurveScheme.deckAction
#print axioms Liu1912.CurveScheme.deckAction

#check Liu1912.CurveScheme.deck_prime
#print axioms Liu1912.CurveScheme.deck_prime

#check Liu1912.CurveScheme.deck_stabilizer
#print axioms Liu1912.CurveScheme.deck_stabilizer

#check Liu1912.CurveScheme.stable_preimage
#print axioms Liu1912.CurveScheme.stable_preimage

#check Liu1912.CurveScheme.genericPull_one
#print axioms Liu1912.CurveScheme.genericPull_one

#check Liu1912.CurveScheme.genericPull_comp
#print axioms Liu1912.CurveScheme.genericPull_comp

#check Liu1912.CurveScheme.fieldAction
#print axioms Liu1912.CurveScheme.fieldAction

#check Liu1912.CurveScheme.deck_generic
#print axioms Liu1912.CurveScheme.deck_generic

#check Liu1912.CurveScheme.galois_sections
#print axioms Liu1912.CurveScheme.galois_sections

#check Liu1912.CurveScheme.etale_dedekind
#print axioms Liu1912.CurveScheme.etale_dedekind

#check Liu1912.CurveScheme.smooth_normal
#print axioms Liu1912.CurveScheme.smooth_normal

#check Liu1912.CurveScheme.smooth_normal_above
#print axioms Liu1912.CurveScheme.smooth_normal_above

#check Liu1912.Curve.galois_field_of_degree
#print axioms Liu1912.Curve.galois_field_of_degree

#check Liu1912.Curve.galois_of_degree
#print axioms Liu1912.Curve.galois_of_degree

#check Liu1912.Curve.faithful_of_free_orbit
#print axioms Liu1912.Curve.faithful_of_free_orbit

#check Liu1912.Curve.degree_of_torsor_fibre
#print axioms Liu1912.Curve.degree_of_torsor_fibre

#check Liu1912.Curve.galois_of_torsor_fibre
#print axioms Liu1912.Curve.galois_of_torsor_fibre

#check Liu1912.CurveScheme.deck_scalar
#print axioms Liu1912.CurveScheme.deck_scalar

#check Liu1912.CurveScheme.deck_prime_orbit
#print axioms Liu1912.CurveScheme.deck_prime_orbit

#check Liu1912.CurveScheme.unramified_sections
#print axioms Liu1912.CurveScheme.unramified_sections

#check Liu1912.CurveScheme.galois_generic_of_torsor
#print axioms Liu1912.CurveScheme.galois_generic_of_torsor

#check Liu1912.CurveScheme.generic_dominant
#print axioms Liu1912.CurveScheme.generic_dominant

#check Liu1912.CurveScheme.spec_generic
#print axioms Liu1912.CurveScheme.spec_generic

#check Liu1912.CurveScheme.inv_over
#print axioms Liu1912.CurveScheme.inv_over

#check Liu1912.CurveScheme.field_faithful
#print axioms Liu1912.CurveScheme.field_faithful

#check Liu1912.CurveScheme.field_commutes
#print axioms Liu1912.CurveScheme.field_commutes

#check Liu1912.CurveScheme.galois_of_degree
#print axioms Liu1912.CurveScheme.galois_of_degree

#check Liu1912.CurveScheme.local_pointPull
#print axioms Liu1912.CurveScheme.local_pointPull

#check Liu1912.CurveScheme.completedPull
#print axioms Liu1912.CurveScheme.completedPull

#check Liu1912.CurveScheme.completedPull_rfl
#print axioms Liu1912.CurveScheme.completedPull_rfl

#check Liu1912.CurveScheme.pointed_square
#print axioms Liu1912.CurveScheme.pointed_square

#check Liu1912.CurveScheme.deck_square
#print axioms Liu1912.CurveScheme.deck_square

#check Liu1912.CurveScheme.germConstant
#print axioms Liu1912.CurveScheme.germConstant

#check Liu1912.CurveScheme.ComplexDisc
#print axioms Liu1912.CurveScheme.ComplexDisc

#check Liu1912.CurveScheme.germConstant_eq
#print axioms Liu1912.CurveScheme.germConstant_eq

#check Liu1912.CurveScheme.chart_iff
#print axioms Liu1912.CurveScheme.chart_iff

#check Liu1912.CurveScheme.pull_iff
#print axioms Liu1912.CurveScheme.pull_iff

#check Liu1912.CurveScheme.BranchChart
#print axioms Liu1912.CurveScheme.BranchChart

#check Liu1912.CurveScheme.OrdinaryChart
#print axioms Liu1912.CurveScheme.OrdinaryChart

#check Liu1912.CurveScheme.BranchChart.square
#print axioms Liu1912.CurveScheme.BranchChart.square

#check Liu1912.CurveScheme.OrdinaryChart.parameter_above
#print axioms Liu1912.CurveScheme.OrdinaryChart.parameter_above

#check Liu1912.CurveScheme.disc_of_parameter
#print axioms Liu1912.CurveScheme.disc_of_parameter

#check Liu1912.CurveScheme.charts
#print axioms Liu1912.CurveScheme.charts

#check Liu1912.CurveScheme.EtaleOrbit
#print axioms Liu1912.CurveScheme.EtaleOrbit

#check Liu1912.CurveScheme.galois_of_open
#print axioms Liu1912.CurveScheme.galois_of_open

#check Liu1912.CurveScheme.geometric_parameters
#print axioms Liu1912.CurveScheme.geometric_parameters

#check Liu1912.CurveScheme.RamifiedOn
#print axioms Liu1912.CurveScheme.RamifiedOn

#check Liu1912.CurveScheme.ramified_on_curve
#print axioms Liu1912.CurveScheme.ramified_on_curve

#check Liu1912.CurveScheme.OrdinaryOn
#print axioms Liu1912.CurveScheme.OrdinaryOn

#check Liu1912.CurveScheme.unramified_on_curve
#print axioms Liu1912.CurveScheme.unramified_on_curve

#check Liu1912.CurveScheme.domain_of_generator
#print axioms Liu1912.CurveScheme.domain_of_generator

#check Liu1912.CurveScheme.etale_generator
#print axioms Liu1912.CurveScheme.etale_generator

#check Liu1912.CurveScheme.etale_local_domain
#print axioms Liu1912.CurveScheme.etale_local_domain

#check Liu1912.CurveScheme.smooth_stalk_domain
#print axioms Liu1912.CurveScheme.smooth_stalk_domain

#check Liu1912.CurveScheme.component_at_domain
#print axioms Liu1912.CurveScheme.component_at_domain

#check Liu1912.CurveScheme.integral_of_stalk_domains
#print axioms Liu1912.CurveScheme.integral_of_stalk_domains

#check Liu1912.CurveScheme.integral_of_smooth_connected
#print axioms Liu1912.CurveScheme.integral_of_smooth_connected

#check Liu1912.CurveScheme.subsingleton_irreducible_closed
#print axioms Liu1912.CurveScheme.subsingleton_irreducible_closed

#check Liu1912.CurveScheme.closed_of_ne_generic
#print axioms Liu1912.CurveScheme.closed_of_ne_generic

#check Liu1912.CurveScheme.finite_proper_closed
#print axioms Liu1912.CurveScheme.finite_proper_closed

#check Liu1912.CurveScheme.dominant_of_nonconstant
#print axioms Liu1912.CurveScheme.dominant_of_nonconstant

#check Liu1912.CurveScheme.finite_surjective_of_dominant
#print axioms Liu1912.CurveScheme.finite_surjective_of_dominant

#check Liu1912.CurveScheme.finite_surjective_of_nonconstant
#print axioms Liu1912.CurveScheme.finite_surjective_of_nonconstant

#check Liu1912.CurveScheme.RegularPart
#print axioms Liu1912.CurveScheme.RegularPart

#check Liu1912.CurveScheme.RegularPart.connected_model
#print axioms Liu1912.CurveScheme.RegularPart.connected_model

#check Liu1912.CurveScheme.RegularPart.dominant
#print axioms Liu1912.CurveScheme.RegularPart.dominant

#check Liu1912.CurveScheme.RegularPart.affine_orbit
#print axioms Liu1912.CurveScheme.RegularPart.affine_orbit

#check Liu1912.CurveScheme.RegularPart.curves
#print axioms Liu1912.CurveScheme.RegularPart.curves

#check Liu1912.CurveScheme.exists_parameter
#print axioms Liu1912.CurveScheme.exists_parameter

#check Liu1912.CurveScheme.parameter_of_stalk
#print axioms Liu1912.CurveScheme.parameter_of_stalk

#check Liu1912.CurveScheme.RegularPart.square
#print axioms Liu1912.CurveScheme.RegularPart.square

#check Liu1912.CurveScheme.RegularPart.ordinary
#print axioms Liu1912.CurveScheme.RegularPart.ordinary

#check Liu1912.CurveScheme.Extend.exists_sectionPull
#print axioms Liu1912.CurveScheme.Extend.exists_sectionPull

#check Liu1912.CurveScheme.Extend.sectionPull
#print axioms Liu1912.CurveScheme.Extend.sectionPull

#check Liu1912.CurveScheme.Extend.app_sectionPull
#print axioms Liu1912.CurveScheme.Extend.app_sectionPull

#check Liu1912.CurveScheme.Extend.sectionPull_apply
#print axioms Liu1912.CurveScheme.Extend.sectionPull_apply

#check Liu1912.CurveScheme.Extend.empty_sections
#print axioms Liu1912.CurveScheme.Extend.empty_sections

#check Liu1912.CurveScheme.Extend.eq_sectionPull
#print axioms Liu1912.CurveScheme.Extend.eq_sectionPull

#check Liu1912.CurveScheme.Extend.sectionPull_naturality
#print axioms Liu1912.CurveScheme.Extend.sectionPull_naturality

#check Liu1912.CurveScheme.Extend.extend
#print axioms Liu1912.CurveScheme.Extend.extend

#check Liu1912.CurveScheme.Extend.ι_extend
#print axioms Liu1912.CurveScheme.Extend.ι_extend

#check Liu1912.CurveScheme.Extend.fromSpec_extend
#print axioms Liu1912.CurveScheme.Extend.fromSpec_extend

#check Liu1912.CurveScheme.Extend.hom_ext
#print axioms Liu1912.CurveScheme.Extend.hom_ext

#check Liu1912.CurveScheme.Extend.extend_over
#print axioms Liu1912.CurveScheme.Extend.extend_over

#check Liu1912.CurveScheme.Extend.preimage_stable
#print axioms Liu1912.CurveScheme.Extend.preimage_stable

#check Liu1912.CurveScheme.Extend.eq_extend
#print axioms Liu1912.CurveScheme.Extend.eq_extend

#check Liu1912.CurveScheme.Extend.genericPull_of_eq_extend
#print axioms Liu1912.CurveScheme.Extend.genericPull_of_eq_extend

#check Liu1912.CurveScheme.Extend.extend_comp_id
#print axioms Liu1912.CurveScheme.Extend.extend_comp_id

#check Liu1912.CurveScheme.extendAut
#print axioms Liu1912.CurveScheme.extendAut

#check Liu1912.CurveScheme.extendAut_over
#print axioms Liu1912.CurveScheme.extendAut_over

#check Liu1912.CurveScheme.genericPull_extendAut
#print axioms Liu1912.CurveScheme.genericPull_extendAut

#check Liu1912.CurveScheme.eq_extendAut
#print axioms Liu1912.CurveScheme.eq_extendAut

#check Liu1912.CurveScheme.existsUnique_extendAut
#print axioms Liu1912.CurveScheme.existsUnique_extendAut

#check Liu1912.CurveScheme.extendDeck
#print axioms Liu1912.CurveScheme.extendDeck

#check Liu1912.CurveScheme.extendDeck_over
#print axioms Liu1912.CurveScheme.extendDeck_over

#check Liu1912.CurveScheme.genericPull_extendDeck
#print axioms Liu1912.CurveScheme.genericPull_extendDeck

#check Liu1912.CurveScheme.eq_extendDeck
#print axioms Liu1912.CurveScheme.eq_extendDeck

#check Liu1912.CurveScheme.existsUnique_extendDeck
#print axioms Liu1912.CurveScheme.existsUnique_extendDeck

#check Liu1912.CurveScheme.exists_deck_of_generic_galois
#print axioms Liu1912.CurveScheme.exists_deck_of_generic_galois

#check Liu1912.CurveScheme.deck_ext_open
#print axioms Liu1912.CurveScheme.deck_ext_open

#check Liu1912.CurveScheme.existsUnique_extendAut_affine
#print axioms Liu1912.CurveScheme.existsUnique_extendAut_affine

#check Liu1912.CurveScheme.existsUnique_extendAut_open
#print axioms Liu1912.CurveScheme.existsUnique_extendAut_open

#check Liu1912.CurveScheme.existsUnique_extendDeck_open
#print axioms Liu1912.CurveScheme.existsUnique_extendDeck_open

#check Liu1912.CurveScheme.exists_deck_of_open_orbit
#print axioms Liu1912.CurveScheme.exists_deck_of_open_orbit

#check Liu1912.CurveScheme.extend_regular_cover
#print axioms Liu1912.CurveScheme.extend_regular_cover

#check Liu1912.CurveScheme.parameters_of_regular_cover
#print axioms Liu1912.CurveScheme.parameters_of_regular_cover

#check Liu1912.Curve.TestFunction
#print axioms Liu1912.Curve.TestFunction

#check Liu1912.Curve.extend_parameter
#print axioms Liu1912.Curve.extend_parameter

#check Liu1912.Curve.Model.exists_test
#print axioms Liu1912.Curve.Model.exists_test

#check Liu1912.Curve.Model.test_nonzero
#print axioms Liu1912.Curve.Model.test_nonzero

#check Liu1912.Curve.Model.realize_iff
#print axioms Liu1912.Curve.Model.realize_iff

#check Liu1912.Curve.Model.parameter_order
#print axioms Liu1912.Curve.Model.parameter_order

#check Liu1912.Fibre.Affine.onFormalFibre_one
#print axioms Liu1912.Fibre.Affine.onFormalFibre_one

#check Liu1912.Fibre.Affine.RamifiedAt.test_functions
#print axioms Liu1912.Fibre.Affine.RamifiedAt.test_functions

#check Liu1912.Fibre.Affine.UnramifiedAt.test_functions
#print axioms Liu1912.Fibre.Affine.UnramifiedAt.test_functions

#check Liu1912.FormalMap.compose
#print axioms Liu1912.FormalMap.compose

#check Liu1912.FormalMap.undo
#print axioms Liu1912.FormalMap.undo

#check Liu1912.Curve.inverse_le
#print axioms Liu1912.Curve.inverse_le

#check Liu1912.Curve.transportEquiv
#print axioms Liu1912.Curve.transportEquiv

#check Liu1912.Curve.moveChart
#print axioms Liu1912.Curve.moveChart

#check Liu1912.Curve.moveChart_apply
#print axioms Liu1912.Curve.moveChart_apply

#check Liu1912.Curve.moveChart_complex
#print axioms Liu1912.Curve.moveChart_complex

#check Liu1912.Curve.moveChart_pull
#print axioms Liu1912.Curve.moveChart_pull

#check Liu1912.Fibre.Affine.image_move
#print axioms Liu1912.Fibre.Affine.image_move

#check Liu1912.Fibre.Affine.along_image
#print axioms Liu1912.Fibre.Affine.along_image

#check Liu1912.Fibre.Affine.formal_move
#print axioms Liu1912.Fibre.Affine.formal_move

#check Liu1912.Fibre.Affine.moved_choices
#print axioms Liu1912.Fibre.Affine.moved_choices

#check Liu1912.Fibre.Affine.ordinary_moved_chart
#print axioms Liu1912.Fibre.Affine.ordinary_moved_chart

#check Liu1912.Fibre.Affine.formal_move_choices
#print axioms Liu1912.Fibre.Affine.formal_move_choices

#check Liu1912.Fibre.Affine.compare_generic
#print axioms Liu1912.Fibre.Affine.compare_generic

#check Liu1912.Fibre.Affine.generic_move_choices
#print axioms Liu1912.Fibre.Affine.generic_move_choices

#check Liu1912.Fibre.Affine.generic_move_order
#print axioms Liu1912.Fibre.Affine.generic_move_order

#check Liu1912.CurveSpec.space
#print axioms Liu1912.CurveSpec.space

#check Liu1912.CurveSpec.point
#print axioms Liu1912.CurveSpec.point

#check Liu1912.CurveSpec.base
#print axioms Liu1912.CurveSpec.base

#check Liu1912.CurveSpec.Support
#print axioms Liu1912.CurveSpec.Support

#check Liu1912.CurveSpec.base_point
#print axioms Liu1912.CurveSpec.base_point

#check Liu1912.CurveSpec.supportEquiv
#print axioms Liu1912.CurveSpec.supportEquiv

#check Liu1912.CurveSpec.supportEquiv_apply
#print axioms Liu1912.CurveSpec.supportEquiv_apply

#check Liu1912.CurveSpec.base_finite
#print axioms Liu1912.CurveSpec.base_finite

#check Liu1912.CurveSpec.base_surjective
#print axioms Liu1912.CurveSpec.base_surjective

#check Liu1912.CurveSpec.sheet
#print axioms Liu1912.CurveSpec.sheet

#check Liu1912.CurveSpec.sheet_over
#print axioms Liu1912.CurveSpec.sheet_over

#check Liu1912.CurveSpec.sheet_point
#print axioms Liu1912.CurveSpec.sheet_point

#check Liu1912.CurveSpec.sheet_closed
#print axioms Liu1912.CurveSpec.sheet_closed

#check Liu1912.CurveSpec.sheet_finite
#print axioms Liu1912.CurveSpec.sheet_finite

#check Liu1912.CurveSpec.sheet_surjective
#print axioms Liu1912.CurveSpec.sheet_surjective

#check Liu1912.CurveSpec.quotient_finite
#print axioms Liu1912.CurveSpec.quotient_finite

#check Liu1912.CurveSpec.quotient_surjective
#print axioms Liu1912.CurveSpec.quotient_surjective

#check Liu1912.CurveSpec.orbitSupport
#print axioms Liu1912.CurveSpec.orbitSupport

#check Liu1912.CurveSpec.orbitSupport_apply
#print axioms Liu1912.CurveSpec.orbitSupport_apply

#check Liu1912.CurveSpec.sheet_eq
#print axioms Liu1912.CurveSpec.sheet_eq

#check Liu1912.CurveSpec.labelSupport
#print axioms Liu1912.CurveSpec.labelSupport

#check Liu1912.CurveSpec.labelSupport_apply
#print axioms Liu1912.CurveSpec.labelSupport_apply

#check Liu1912.CurveSpec.formal_square
#print axioms Liu1912.CurveSpec.formal_square

#check Liu1912.CurveSpec.germ
#print axioms Liu1912.CurveSpec.germ

#check Liu1912.CurveSpec.pointPull_self
#print axioms Liu1912.CurveSpec.pointPull_self

#check Liu1912.CurveSpec.germ_pull
#print axioms Liu1912.CurveSpec.germ_pull

#check Liu1912.CurveSpec.completed
#print axioms Liu1912.CurveSpec.completed

#check Liu1912.CurveSpec.completed_apply
#print axioms Liu1912.CurveSpec.completed_apply

#check Liu1912.CurveSpec.germ_le
#print axioms Liu1912.CurveSpec.germ_le

#check Liu1912.CurveSpec.completed_square
#print axioms Liu1912.CurveSpec.completed_square

#check Liu1912.CurveSpec.completedOver
#print axioms Liu1912.CurveSpec.completedOver

#check Liu1912.CurveSpec.formalFamily
#print axioms Liu1912.CurveSpec.formalFamily

#check Liu1912.CurveSpec.formalFamily_apply
#print axioms Liu1912.CurveSpec.formalFamily_apply

#check Liu1912.CurveSpec.completedOver_apply
#print axioms Liu1912.CurveSpec.completedOver_apply

#check Liu1912.CurveSpec.base_square
#print axioms Liu1912.CurveSpec.base_square

#check Liu1912.CurveSpec.evalOnSheet
#print axioms Liu1912.CurveSpec.evalOnSheet

#check Liu1912.CurveSpec.sheet_square
#print axioms Liu1912.CurveSpec.sheet_square

#check Liu1912.CurveSpec.evalOnSheet_apply
#print axioms Liu1912.CurveSpec.evalOnSheet_apply

#check Liu1912.CurveSpec.onFormalFibre_eq
#print axioms Liu1912.CurveSpec.onFormalFibre_eq

#check Liu1912.CurveSpec.local_le
#print axioms Liu1912.CurveSpec.local_le

#check Liu1912.CurveSpec.local_leftInverse
#print axioms Liu1912.CurveSpec.local_leftInverse

#check Liu1912.CurveSpec.localEquiv
#print axioms Liu1912.CurveSpec.localEquiv

#check Liu1912.CurveSpec.fromOpen
#print axioms Liu1912.CurveSpec.fromOpen

#check Liu1912.CurveSpec.fromOpen_app
#print axioms Liu1912.CurveSpec.fromOpen_app

#check Liu1912.CurveSpec.fromOpen_point
#print axioms Liu1912.CurveSpec.fromOpen_point

#check Liu1912.CurveSpec.top_germ
#print axioms Liu1912.CurveSpec.top_germ

#check Liu1912.CurveSpec.fromOpen_germ
#print axioms Liu1912.CurveSpec.fromOpen_germ

#check Liu1912.CurveSpec.completedIso
#print axioms Liu1912.CurveSpec.completedIso

#check Liu1912.CurveSpec.toAmbient
#print axioms Liu1912.CurveSpec.toAmbient

#check Liu1912.CurveSpec.fromOpen_square
#print axioms Liu1912.CurveSpec.fromOpen_square

#check Liu1912.CurveSpec.chartSheet
#print axioms Liu1912.CurveSpec.chartSheet

#check Liu1912.CurveSpec.chartSheet_over
#print axioms Liu1912.CurveSpec.chartSheet_over

#check Liu1912.CurveSpec.chartSheet_finite
#print axioms Liu1912.CurveSpec.chartSheet_finite

#check Liu1912.CurveSpec.chartSheet_surjective
#print axioms Liu1912.CurveSpec.chartSheet_surjective

#check Liu1912.CurveSpec.above
#print axioms Liu1912.CurveSpec.above

#check Liu1912.CurveSpec.chartSheet_point
#print axioms Liu1912.CurveSpec.chartSheet_point

#check Liu1912.CurveSpec.evalOnChart
#print axioms Liu1912.CurveSpec.evalOnChart

#check Liu1912.CurveSpec.chart_square
#print axioms Liu1912.CurveSpec.chart_square

#check Liu1912.CurveSpec.onFormalFibre_chart
#print axioms Liu1912.CurveSpec.onFormalFibre_chart

#check Liu1912.CurveSpec.chartSheet_to_curve
#print axioms Liu1912.CurveSpec.chartSheet_to_curve

#check Liu1912.CurveSpec.over_curve
#print axioms Liu1912.CurveSpec.over_curve

#check Liu1912.CurveSpec.chartSheet_deck
#print axioms Liu1912.CurveSpec.chartSheet_deck

#check Liu1912.CurveSpec.exists_chartSheet
#print axioms Liu1912.CurveSpec.exists_chartSheet

#check Liu1912.CurveSpec.chartSheet_eq
#print axioms Liu1912.CurveSpec.chartSheet_eq

#check Liu1912.CurveSpec.onFormalFibre_curve
#print axioms Liu1912.CurveSpec.onFormalFibre_curve

#check Liu1912.CurveScheme.pull_comp
#print axioms Liu1912.CurveScheme.pull_comp

#check Liu1912.CurveScheme.openPull
#print axioms Liu1912.CurveScheme.openPull

#check Liu1912.CurveScheme.openPull_eq
#print axioms Liu1912.CurveScheme.openPull_eq

#check Liu1912.CurveScheme.toAmbient_pull
#print axioms Liu1912.CurveScheme.toAmbient_pull

#check Liu1912.Fibre.Affine.away_common_denominator
#print axioms Liu1912.Fibre.Affine.away_common_denominator

#check Liu1912.Fibre.Affine.away_common_power
#print axioms Liu1912.Fibre.Affine.away_common_power

#check Liu1912.Fibre.Affine.invariant_away
#print axioms Liu1912.Fibre.Affine.invariant_away

#check Liu1912.CurveTensor.fraction_pushout
#print axioms Liu1912.CurveTensor.fraction_pushout

#check Liu1912.CurveTensor.fractionEquiv
#print axioms Liu1912.CurveTensor.fractionEquiv

#check Liu1912.CurveTensor.fractionEquiv_tmul
#print axioms Liu1912.CurveTensor.fractionEquiv_tmul

#check Liu1912.CurveTensor.fractionEquiv_one_tmul
#print axioms Liu1912.CurveTensor.fractionEquiv_one_tmul

#check Liu1912.CurveTensor.fractionEquiv_symm_tmul
#print axioms Liu1912.CurveTensor.fractionEquiv_symm_tmul

#check Liu1912.CurveTensor.basePull
#print axioms Liu1912.CurveTensor.basePull

#check Liu1912.CurveTensor.field_tower
#print axioms Liu1912.CurveTensor.field_tower

#check Liu1912.CurveTensor.section_tower
#print axioms Liu1912.CurveTensor.section_tower

#check Liu1912.CurveTensor.algebraic_generic
#print axioms Liu1912.CurveTensor.algebraic_generic

#check Liu1912.CurveTensor.sectionsEquiv
#print axioms Liu1912.CurveTensor.sectionsEquiv

#check Liu1912.CurveTensor.sectionsEquiv_tmul
#print axioms Liu1912.CurveTensor.sectionsEquiv_tmul

#check Liu1912.CurveTensor.sectionsEquiv_one_tmul
#print axioms Liu1912.CurveTensor.sectionsEquiv_one_tmul

#check Liu1912.CurveTensor.chartIso
#print axioms Liu1912.CurveTensor.chartIso

#check Liu1912.CurveTensor.chartIso_fromSpec
#print axioms Liu1912.CurveTensor.chartIso_fromSpec

#check Liu1912.CurveTensor.chart_nonempty
#print axioms Liu1912.CurveTensor.chart_nonempty

#check Liu1912.CurveTensor.chartPull
#print axioms Liu1912.CurveTensor.chartPull

#check Liu1912.CurveTensor.chart_fractionRing
#print axioms Liu1912.CurveTensor.chart_fractionRing

#check Liu1912.CurveTensor.chartPull_over
#print axioms Liu1912.CurveTensor.chartPull_over

#check Liu1912.CurveTensor.chartPull_fromSpec
#print axioms Liu1912.CurveTensor.chartPull_fromSpec

#check Liu1912.CurveTensor.chartPull_naturality
#print axioms Liu1912.CurveTensor.chartPull_naturality

#check Liu1912.CurveTensor.chart_tower
#print axioms Liu1912.CurveTensor.chart_tower

#check Liu1912.CurveTensor.chart_algebraic
#print axioms Liu1912.CurveTensor.chart_algebraic

#check Liu1912.CurveTensor.chartEquiv
#print axioms Liu1912.CurveTensor.chartEquiv

#check Liu1912.CurveTensor.chartEquiv_tmul
#print axioms Liu1912.CurveTensor.chartEquiv_tmul

#check Liu1912.CurveTensor.chartEquiv_one_tmul
#print axioms Liu1912.CurveTensor.chartEquiv_one_tmul

#check Liu1912.CurveTensor.chartEquiv_naturality
#print axioms Liu1912.CurveTensor.chartEquiv_naturality

#check Liu1912.CurveTensor.modelEquiv
#print axioms Liu1912.CurveTensor.modelEquiv

#check Liu1912.CurveTensor.modelEquiv_chart
#print axioms Liu1912.CurveTensor.modelEquiv_chart

#check Liu1912.CurveQuotient.ring
#print axioms Liu1912.CurveQuotient.ring

#check Liu1912.CurveQuotient.res
#print axioms Liu1912.CurveQuotient.res

#check Liu1912.CurveQuotient.deck_res
#print axioms Liu1912.CurveQuotient.deck_res

#check Liu1912.CurveQuotient.restrict
#print axioms Liu1912.CurveQuotient.restrict

#check Liu1912.CurveQuotient.diagram
#print axioms Liu1912.CurveQuotient.diagram

#check Liu1912.CurveQuotient.baseMap
#print axioms Liu1912.CurveQuotient.baseMap

#check Liu1912.CurveQuotient.res_away
#print axioms Liu1912.CurveQuotient.res_away

#check Liu1912.CurveQuotient.res_projection
#print axioms Liu1912.CurveQuotient.res_projection

#check Liu1912.CurveQuotient.compatible
#print axioms Liu1912.CurveQuotient.compatible

#check Liu1912.CurveQuotient.glueData
#print axioms Liu1912.CurveQuotient.glueData

#check Liu1912.CurveQuotient.instIsLocallyDirectedI₀SchemeDirectedCoverCompFunctorGlueDataForget
#print axioms Liu1912.CurveQuotient.instIsLocallyDirectedI₀SchemeDirectedCoverCompFunctorGlueDataForget

#check Liu1912.CurveQuotient.quotient
#print axioms Liu1912.CurveQuotient.quotient

#check Liu1912.CurveQuotient.cover
#print axioms Liu1912.CurveQuotient.cover

#check Liu1912.CurveQuotient.toBase
#print axioms Liu1912.CurveQuotient.toBase

#check Liu1912.CurveQuotient.chart
#print axioms Liu1912.CurveQuotient.chart

#check Liu1912.CurveQuotient.chart_open
#print axioms Liu1912.CurveQuotient.chart_open

#check Liu1912.CurveQuotient.chart_toBase
#print axioms Liu1912.CurveQuotient.chart_toBase

#check Liu1912.CurveQuotient.toBase_preimage
#print axioms Liu1912.CurveQuotient.toBase_preimage

#check Liu1912.CurveQuotient.localLabel
#print axioms Liu1912.CurveQuotient.localLabel

#check Liu1912.CurveQuotient.label
#print axioms Liu1912.CurveQuotient.label

#check Liu1912.CurveQuotient.ι_label
#print axioms Liu1912.CurveQuotient.ι_label

#check Liu1912.CurveQuotient.label_toBase
#print axioms Liu1912.CurveQuotient.label_toBase

#check Liu1912.CurveQuotient.label_deck
#print axioms Liu1912.CurveQuotient.label_deck

#check Liu1912.CurveQuotient.toBase_finite
#print axioms Liu1912.CurveQuotient.toBase_finite

#check Liu1912.CurveQuotient.label_surjective
#print axioms Liu1912.CurveQuotient.label_surjective

#check Liu1912.CurveQuotient.label_finite
#print axioms Liu1912.CurveQuotient.label_finite

#check Liu1912.CurveQuotient.toBase_surjective
#print axioms Liu1912.CurveQuotient.toBase_surjective

#check Liu1912.CurveQuotient.quotient_integral
#print axioms Liu1912.CurveQuotient.quotient_integral

#check Liu1912.CurveFibre.Points
#print axioms Liu1912.CurveFibre.Points

#check Liu1912.CurveFibre.Functions
#print axioms Liu1912.CurveFibre.Functions

#check Liu1912.CurveFibre.Test
#print axioms Liu1912.CurveFibre.Test

#check Liu1912.CurveFibre.prescribe
#print axioms Liu1912.CurveFibre.prescribe

#check Liu1912.CurveFibre.chart_over
#print axioms Liu1912.CurveFibre.chart_over

#check Liu1912.CurveFibre.toPoint
#print axioms Liu1912.CurveFibre.toPoint

#check Liu1912.CurveFibre.points_bijective
#print axioms Liu1912.CurveFibre.points_bijective

#check Liu1912.CurveFibre.pointsEquiv
#print axioms Liu1912.CurveFibre.pointsEquiv

#check Liu1912.CurveFibre.discEquiv
#print axioms Liu1912.CurveFibre.discEquiv

#check Liu1912.CurveFibre.onChart
#print axioms Liu1912.CurveFibre.onChart

#check Liu1912.CurveFibre.onChart_apply
#print axioms Liu1912.CurveFibre.onChart_apply

#check Liu1912.CurveFibre.onChart_pull
#print axioms Liu1912.CurveFibre.onChart_pull

#check Liu1912.CurveFibre.onChart_test
#print axioms Liu1912.CurveFibre.onChart_test

#check Liu1912.CurveFibre.pull_onChart
#print axioms Liu1912.CurveFibre.pull_onChart

#check Liu1912.CurveFibre.onChart_nonzero
#print axioms Liu1912.CurveFibre.onChart_nonzero

#check Liu1912.CurveQuotient.label_over
#print axioms Liu1912.CurveQuotient.label_over

#check Liu1912.CurveQuotient.atLabel
#print axioms Liu1912.CurveQuotient.atLabel

#check Liu1912.CurveQuotient.read
#print axioms Liu1912.CurveQuotient.read

#check Liu1912.CurveQuotient.read_at
#print axioms Liu1912.CurveQuotient.read_at

#check Liu1912.CurveQuotient.label_local
#print axioms Liu1912.CurveQuotient.label_local

#check Liu1912.CurveQuotient.label_eq
#print axioms Liu1912.CurveQuotient.label_eq

#check Liu1912.CurveQuotient.atLabel_eq
#print axioms Liu1912.CurveQuotient.atLabel_eq

#check Liu1912.CurveQuotient.exists_label
#print axioms Liu1912.CurveQuotient.exists_label

#check Liu1912.CurveQuotient.Descent.hom_ext
#print axioms Liu1912.CurveQuotient.Descent.hom_ext

#check Liu1912.CurveQuotient.Descent.restrict_ext
#print axioms Liu1912.CurveQuotient.Descent.restrict_ext

#check Liu1912.CurveQuotient.Descent.clear_denominators
#print axioms Liu1912.CurveQuotient.Descent.clear_denominators

#check Liu1912.CurveQuotient.Descent.clear_equalities
#print axioms Liu1912.CurveQuotient.Descent.clear_equalities

#check Liu1912.CurveQuotient.Descent.resTop
#print axioms Liu1912.CurveQuotient.Descent.resTop

#check Liu1912.CurveQuotient.Descent.resTop_naturality
#print axioms Liu1912.CurveQuotient.Descent.resTop_naturality

#check Liu1912.CurveQuotient.Descent.pullback_away
#print axioms Liu1912.CurveQuotient.Descent.pullback_away

#check Liu1912.CurveQuotient.Descent.basic_ext
#print axioms Liu1912.CurveQuotient.Descent.basic_ext

#check Liu1912.CurveQuotient.Descent.sections_ext
#print axioms Liu1912.CurveQuotient.Descent.sections_ext

#check Liu1912.CurveQuotient.Descent.resTop_appLE
#print axioms Liu1912.CurveQuotient.Descent.resTop_appLE

#check Liu1912.CurveQuotient.Descent.lift_section
#print axioms Liu1912.CurveQuotient.Descent.lift_section

#check Liu1912.CurveQuotient.Descent.lift_basic
#print axioms Liu1912.CurveQuotient.Descent.lift_basic

#check Liu1912.CurveQuotient.Descent.lift_near
#print axioms Liu1912.CurveQuotient.Descent.lift_near

#check Liu1912.CurveQuotient.Descent.existsUnique_desc
#print axioms Liu1912.CurveQuotient.Descent.existsUnique_desc

#check Liu1912.CurveQuotient.localLabel_app
#print axioms Liu1912.CurveQuotient.localLabel_app

#check Liu1912.CurveQuotient.resLE_top
#print axioms Liu1912.CurveQuotient.resLE_top

#check Liu1912.CurveQuotient.localLabel_appTop_ext
#print axioms Liu1912.CurveQuotient.localLabel_appTop_ext

#check Liu1912.CurveQuotient.localLabel_appTop_lift
#print axioms Liu1912.CurveQuotient.localLabel_appTop_lift

#check Liu1912.CurveQuotient.projection_integral
#print axioms Liu1912.CurveQuotient.projection_integral

#check Liu1912.CurveQuotient.localLabel_integral
#print axioms Liu1912.CurveQuotient.localLabel_integral

#check Liu1912.CurveQuotient.localLabel_jointly_surjective
#print axioms Liu1912.CurveQuotient.localLabel_jointly_surjective

#check Liu1912.CurveQuotient.localLabel_ext
#print axioms Liu1912.CurveQuotient.localLabel_ext

#check Liu1912.CurveQuotient.local_existsUnique_desc
#print axioms Liu1912.CurveQuotient.local_existsUnique_desc

#check Liu1912.CurveQuotient.label_ext
#print axioms Liu1912.CurveQuotient.label_ext

#check Liu1912.CurveQuotient.localLabel_transition
#print axioms Liu1912.CurveQuotient.localLabel_transition

#check Liu1912.CurveQuotient.existsUnique_desc
#print axioms Liu1912.CurveQuotient.existsUnique_desc

#check Liu1912.CurveQuotient.existsUnique_desc_over
#print axioms Liu1912.CurveQuotient.existsUnique_desc_over

#check Liu1912.CurveQuotient.label_epi
#print axioms Liu1912.CurveQuotient.label_epi

#check Liu1912.CurveQuotient.formal_comparison
#print axioms Liu1912.CurveQuotient.formal_comparison

#check Liu1912.CurveQuotient.mark
#print axioms Liu1912.CurveQuotient.mark

#check Liu1912.CurveQuotient.divisor
#print axioms Liu1912.CurveQuotient.divisor

#check Liu1912.CurveQuotient.mark_move
#print axioms Liu1912.CurveQuotient.mark_move

#check Liu1912.CurveQuotient.divisor_move
#print axioms Liu1912.CurveQuotient.divisor_move

#check Liu1912.CurveQuotient.divisor_coeff
#print axioms Liu1912.CurveQuotient.divisor_coeff

#check Liu1912.CurveQuotient.pullAt
#print axioms Liu1912.CurveQuotient.pullAt

#check Liu1912.CurveQuotient.pullAt_point
#print axioms Liu1912.CurveQuotient.pullAt_point

#check Liu1912.CurveQuotient.pullAt_move
#print axioms Liu1912.CurveQuotient.pullAt_move

#check Liu1912.CurveQuotient.read_inertia
#print axioms Liu1912.CurveQuotient.read_inertia

#check Liu1912.Fibre.Affine.completed_projection
#print axioms Liu1912.Fibre.Affine.completed_projection

#check Liu1912.CurveQuotient.projection_square
#print axioms Liu1912.CurveQuotient.projection_square

#check Liu1912.CurveQuotient.same_fibre
#print axioms Liu1912.CurveQuotient.same_fibre

#check Liu1912.CurveQuotient.fixed_labels
#print axioms Liu1912.CurveQuotient.fixed_labels

#check Liu1912.CurveQuotient.onto_points
#print axioms Liu1912.CurveQuotient.onto_points

#check Liu1912.CurveQuotient.projection_at
#print axioms Liu1912.CurveQuotient.projection_at

#check Liu1912.CurveScheme.germConstant_pull
#print axioms Liu1912.CurveScheme.germConstant_pull

#check Liu1912.CurveQuotient.label_base_pull
#print axioms Liu1912.CurveQuotient.label_base_pull

#check Liu1912.CurveQuotient.label_constant
#print axioms Liu1912.CurveQuotient.label_constant

#check Liu1912.CurveQuotient.label_inertia
#print axioms Liu1912.CurveQuotient.label_inertia

#check Liu1912.CurveQuotient.TwoMaps
#print axioms Liu1912.CurveQuotient.TwoMaps

#check Liu1912.CurveQuotient.fixed_image
#print axioms Liu1912.CurveQuotient.fixed_image

#check Liu1912.CurveQuotient.fixed_chart
#print axioms Liu1912.CurveQuotient.fixed_chart

#check Liu1912.CurveQuotient.free_chart
#print axioms Liu1912.CurveQuotient.free_chart

#check Liu1912.CurveQuotient.Reflected
#print axioms Liu1912.CurveQuotient.Reflected

#check Liu1912.CurveQuotient.Ordinary
#print axioms Liu1912.CurveQuotient.Ordinary

#check Liu1912.CurveQuotient.reflected
#print axioms Liu1912.CurveQuotient.reflected

#check Liu1912.CurveQuotient.ordinary
#print axioms Liu1912.CurveQuotient.ordinary

#check Liu1912.CurveQuotient.read_eq
#print axioms Liu1912.CurveQuotient.read_eq

#check Liu1912.CurveQuotient.read_elsewhere
#print axioms Liu1912.CurveQuotient.read_elsewhere

#check Liu1912.CurveQuotient.TwoMaps.disc
#print axioms Liu1912.CurveQuotient.TwoMaps.disc

#check Liu1912.CurveQuotient.test_at
#print axioms Liu1912.CurveQuotient.test_at

#check Liu1912.CurveQuotient.Reflected.discs
#print axioms Liu1912.CurveQuotient.Reflected.discs

#check Liu1912.CurveQuotient.Ordinary.discs
#print axioms Liu1912.CurveQuotient.Ordinary.discs

#check Liu1912.CurveQuotient.Reflected.test
#print axioms Liu1912.CurveQuotient.Reflected.test

#check Liu1912.CurveQuotient.Ordinary.test
#print axioms Liu1912.CurveQuotient.Ordinary.test

#check Liu1912.Table.transitive
#print axioms Liu1912.Table.transitive

#check Liu1912.Table.fixed_count
#print axioms Liu1912.Table.fixed_count

#check Liu1912.Table.fixed_D4
#print axioms Liu1912.Table.fixed_D4

#check Liu1912.Table.fixed_E6
#print axioms Liu1912.Table.fixed_E6

#check Liu1912.Table.count_support
#print axioms Liu1912.Table.count_support

#check Liu1912.CurveQuotient.IndexTwo
#print axioms Liu1912.CurveQuotient.IndexTwo

#check Liu1912.CurveQuotient.Reflected.index
#print axioms Liu1912.CurveQuotient.Reflected.index

#check Liu1912.CurveQuotient.Reflected.counts
#print axioms Liu1912.CurveQuotient.Reflected.counts

#check Liu1912.CurveQuotient.Reflected.count_D4
#print axioms Liu1912.CurveQuotient.Reflected.count_D4

#check Liu1912.CurveQuotient.Reflected.count_E6
#print axioms Liu1912.CurveQuotient.Reflected.count_E6

#check Liu1912.CurveScheme.RegularPart.local_geometry
#print axioms Liu1912.CurveScheme.RegularPart.local_geometry

#check Liu1912.CurveScheme.RegularPart.ramified_source
#print axioms Liu1912.CurveScheme.RegularPart.ramified_source

#check Liu1912.CurveScheme.RegularPart.ordinary_source
#print axioms Liu1912.CurveScheme.RegularPart.ordinary_source

#check Liu1912.CurveFibre.support_closed
#print axioms Liu1912.CurveFibre.support_closed

#check Liu1912.CurveFibre.inclusion
#print axioms Liu1912.CurveFibre.inclusion

#check Liu1912.CurveFibre.inject_div
#print axioms Liu1912.CurveFibre.inject_div

#check Liu1912.CurveFibre.degree_closed
#print axioms Liu1912.CurveFibre.degree_closed

#check Liu1912.CurveFibre.finite_support
#print axioms Liu1912.CurveFibre.finite_support

#check Liu1912.CurveQuotient.degree_div
#print axioms Liu1912.CurveQuotient.degree_div

#check Liu1912.CurveQuotient.label_onto_iff
#print axioms Liu1912.CurveQuotient.label_onto_iff

#check Liu1912.CurveQuotient.div_onto
#print axioms Liu1912.CurveQuotient.div_onto

#check Liu1912.CurveFibre.inclusion_coeff
#print axioms Liu1912.CurveFibre.inclusion_coeff

#check Liu1912.CurveFibre.outside_coeff
#print axioms Liu1912.CurveFibre.outside_coeff

#check Liu1912.CurveFibre.supported_iff
#print axioms Liu1912.CurveFibre.supported_iff

#check Liu1912.CurveQuotient.Ordinary.points
#print axioms Liu1912.CurveQuotient.Ordinary.points

#check Liu1912.CurveQuotient.Ordinary.divisors
#print axioms Liu1912.CurveQuotient.Ordinary.divisors

#check Liu1912.CurveQuotient.Reflected.points
#print axioms Liu1912.CurveQuotient.Reflected.points

#check Liu1912.CurveQuotient.Reflected.points_proj
#print axioms Liu1912.CurveQuotient.Reflected.points_proj

#check Liu1912.CurveQuotient.Reflected.divisors
#print axioms Liu1912.CurveQuotient.Reflected.divisors

#check Liu1912.CurveQuotient.Coequalizer.copies
#print axioms Liu1912.CurveQuotient.Coequalizer.copies

#check Liu1912.CurveQuotient.Coequalizer.inc
#print axioms Liu1912.CurveQuotient.Coequalizer.inc

#check Liu1912.CurveQuotient.Coequalizer.action
#print axioms Liu1912.CurveQuotient.Coequalizer.action

#check Liu1912.CurveQuotient.Coequalizer.forgetG
#print axioms Liu1912.CurveQuotient.Coequalizer.forgetG

#check Liu1912.CurveQuotient.Coequalizer.projection
#print axioms Liu1912.CurveQuotient.Coequalizer.projection

#check Liu1912.CurveQuotient.Coequalizer.diagonal
#print axioms Liu1912.CurveQuotient.Coequalizer.diagonal

#check Liu1912.CurveQuotient.Coequalizer.is_coequalizer
#print axioms Liu1912.CurveQuotient.Coequalizer.is_coequalizer

#check Liu1912.CurveQuotient.Coequalizer.unique_iso_over
#print axioms Liu1912.CurveQuotient.Coequalizer.unique_iso_over

#check Liu1912.CurveSanity.global_label_does_not_imply_onto_at_one_point
#print axioms Liu1912.CurveSanity.global_label_does_not_imply_onto_at_one_point

#check Liu1912.CurveSanity.wrong_inverse
#print axioms Liu1912.CurveSanity.wrong_inverse

#check Liu1912.CurveQuotient.formal_neighbourhood
#print axioms Liu1912.CurveQuotient.formal_neighbourhood

#check Liu1912.CurveGlobal.expansion
#print axioms Liu1912.CurveGlobal.expansion

#check Liu1912.CurveGlobal.expansion_stalk
#print axioms Liu1912.CurveGlobal.expansion_stalk

#check Liu1912.CurveGlobal.expansion_section
#print axioms Liu1912.CurveGlobal.expansion_section

#check Liu1912.CurveGlobal.quadratic_tower
#print axioms Liu1912.CurveGlobal.quadratic_tower

#check Liu1912.CurveGlobal.split_tower
#print axioms Liu1912.CurveGlobal.split_tower

#check Liu1912.CurveGlobal.chart_pullback
#print axioms Liu1912.CurveGlobal.chart_pullback

#check Liu1912.CurveGlobal.label_pull
#print axioms Liu1912.CurveGlobal.label_pull

#check Liu1912.CurveGlobal.sheet_tmul
#print axioms Liu1912.CurveGlobal.sheet_tmul

#check Liu1912.CurveGlobal.base_compatibility
#print axioms Liu1912.CurveGlobal.base_compatibility

#check Liu1912.CurveGlobal.model_sheet
#print axioms Liu1912.CurveGlobal.model_sheet

#check Liu1912.CurveGlobal.difference_units
#print axioms Liu1912.CurveGlobal.difference_units

#check Liu1912.CurveGlobal.split_algebra
#print axioms Liu1912.CurveGlobal.split_algebra

#check Liu1912.CurveGlobal.splitProjection
#print axioms Liu1912.CurveGlobal.splitProjection

#check Liu1912.CurveGlobal.splitProjection_tmul
#print axioms Liu1912.CurveGlobal.splitProjection_tmul

#check Liu1912.CurveGlobal.split_points
#print axioms Liu1912.CurveGlobal.split_points

#check Liu1912.CurveGlobal.ramified
#print axioms Liu1912.CurveGlobal.ramified

#check Liu1912.CurveGlobal.ordinary
#print axioms Liu1912.CurveGlobal.ordinary

#check Liu1912.CurveFibre.Meromorphic
#print axioms Liu1912.CurveFibre.Meromorphic

#check Liu1912.CurveFibre.regular
#print axioms Liu1912.CurveFibre.regular

#check Liu1912.CurveFibre.numerator_denominator
#print axioms Liu1912.CurveFibre.numerator_denominator

#check Liu1912.CurveFibre.regular_ext
#print axioms Liu1912.CurveFibre.regular_ext

#check Liu1912.CurveFibre.factorEquiv
#print axioms Liu1912.CurveFibre.factorEquiv

#check Liu1912.CurveFibre.factor_regular
#print axioms Liu1912.CurveFibre.factor_regular

#check Liu1912.CurveFibre.series
#print axioms Liu1912.CurveFibre.series

#check Liu1912.CurveFibre.series_regular
#print axioms Liu1912.CurveFibre.series_regular

#check Liu1912.CurveFibre.series_change
#print axioms Liu1912.CurveFibre.series_change

#check Liu1912.CurveFibre.series_order
#print axioms Liu1912.CurveFibre.series_order

#check Liu1912.CurveFibre.factor_series
#print axioms Liu1912.CurveFibre.factor_series

#check Liu1912.CurveFibre.allSeries
#print axioms Liu1912.CurveFibre.allSeries

#check Liu1912.CurveFibre.allSeries_apply
#print axioms Liu1912.CurveFibre.allSeries_apply

#check Liu1912.CurveFibre.regular_unit_iff
#print axioms Liu1912.CurveFibre.regular_unit_iff

#check Liu1912.CurveFibre.orders
#print axioms Liu1912.CurveFibre.orders

#check Liu1912.CurveFibre.orders_coeff
#print axioms Liu1912.CurveFibre.orders_coeff

#check Liu1912.CurveFibre.orders_independent
#print axioms Liu1912.CurveFibre.orders_independent

#check Liu1912.CurveFibre.orders_onto
#print axioms Liu1912.CurveFibre.orders_onto

#check Liu1912.CurveFibre.orders_mul
#print axioms Liu1912.CurveFibre.orders_mul

#check Liu1912.CurveFibre.orders_zero_iff
#print axioms Liu1912.CurveFibre.orders_zero_iff

#check Liu1912.CurveFibre.test_orders
#print axioms Liu1912.CurveFibre.test_orders

#check Liu1912.CurveQuotient.Presentation
#print axioms Liu1912.CurveQuotient.Presentation

#check Liu1912.CurveQuotient.Presentation.localRead
#print axioms Liu1912.CurveQuotient.Presentation.localRead

#check Liu1912.CurveQuotient.Presentation.localRead_regular
#print axioms Liu1912.CurveQuotient.Presentation.localRead_regular

#check Liu1912.CurveQuotient.Presentation.localRead_apply
#print axioms Liu1912.CurveQuotient.Presentation.localRead_apply

#check Liu1912.CurveQuotient.Presentation.localRead_unique
#print axioms Liu1912.CurveQuotient.Presentation.localRead_unique

#check Liu1912.CurveQuotient.Presentation.local_map
#print axioms Liu1912.CurveQuotient.Presentation.local_map

#check Liu1912.CurveQuotient.Presentation.conjugate
#print axioms Liu1912.CurveQuotient.Presentation.conjugate

#check Liu1912.CurveQuotient.Presentation.agree_at
#print axioms Liu1912.CurveQuotient.Presentation.agree_at

#check Liu1912.CurveQuotient.Presentation.ramified_ext
#print axioms Liu1912.CurveQuotient.Presentation.ramified_ext

#check Liu1912.CurveQuotient.Presentation.ordinary_ext
#print axioms Liu1912.CurveQuotient.Presentation.ordinary_ext

#check Liu1912.CurveQuotient.Presentation.unique
#print axioms Liu1912.CurveQuotient.Presentation.unique

#check Liu1912.CurveFibre.unitEquiv
#print axioms Liu1912.CurveFibre.unitEquiv

#check Liu1912.CurveFibre.valuation
#print axioms Liu1912.CurveFibre.valuation

#check Liu1912.CurveFibre.valuation_coeff
#print axioms Liu1912.CurveFibre.valuation_coeff

#check Liu1912.CurveFibre.valuation_onto
#print axioms Liu1912.CurveFibre.valuation_onto

#check Liu1912.CurveFibre.valuation_mul
#print axioms Liu1912.CurveFibre.valuation_mul

#check Liu1912.CurveFibre.valuation_independent
#print axioms Liu1912.CurveFibre.valuation_independent

#check Liu1912.CurveFibre.valuation_zero
#print axioms Liu1912.CurveFibre.valuation_zero

#check Liu1912.CurveFibre.valuation_test
#print axioms Liu1912.CurveFibre.valuation_test

#check Liu1912.CurveQuotient.Presentation.realize
#print axioms Liu1912.CurveQuotient.Presentation.realize

#check Liu1912.CurveQuotient.Presentation.order
#print axioms Liu1912.CurveQuotient.Presentation.order

#check Liu1912.CurveQuotient.Presentation.ordinary_order
#print axioms Liu1912.CurveQuotient.Presentation.ordinary_order

#check Liu1912.CurveQuotient.Presentation.reflected_order
#print axioms Liu1912.CurveQuotient.Presentation.reflected_order

#check Liu1912.CurveQuotient.reindex_coeff
#print axioms Liu1912.CurveQuotient.reindex_coeff

#check Liu1912.CurveQuotient.Presentation.pullOrder
#print axioms Liu1912.CurveQuotient.Presentation.pullOrder

#check Liu1912.CurveQuotient.Presentation.induced
#print axioms Liu1912.CurveQuotient.Presentation.induced

#check Liu1912.CurveQuotient.of_formal
#print axioms Liu1912.CurveQuotient.of_formal

#check Liu1912.CurveFibre.total
#print axioms Liu1912.CurveFibre.total

#check Liu1912.CurveFibre.along_fibre
#print axioms Liu1912.CurveFibre.along_fibre

#check Liu1912.CurveFibre.puncture
#print axioms Liu1912.CurveFibre.puncture

#check Liu1912.CurveFibre.basePull
#print axioms Liu1912.CurveFibre.basePull

#check Liu1912.CurveFibre.change_order
#print axioms Liu1912.CurveFibre.change_order

#check Liu1912.CurveQuotient.TwoMaps.lower_order
#print axioms Liu1912.CurveQuotient.TwoMaps.lower_order

#check Liu1912.CurveQuotient.Reflected.base_order
#print axioms Liu1912.CurveQuotient.Reflected.base_order

#check Liu1912.CurveQuotient.Ordinary.base_order
#print axioms Liu1912.CurveQuotient.Ordinary.base_order

#check Liu1912.CurveQuotient.Reflected.invert
#print axioms Liu1912.CurveQuotient.Reflected.invert

#check Liu1912.CurveQuotient.Ordinary.invert
#print axioms Liu1912.CurveQuotient.Ordinary.invert

#check Liu1912.CurveExamples.E
#print axioms Liu1912.CurveExamples.E

#check Liu1912.CurveExamples.finite_E
#print axioms Liu1912.CurveExamples.finite_E

#check Liu1912.CurveExamples.π
#print axioms Liu1912.CurveExamples.π

#check Liu1912.CurveExamples.finite_double
#print axioms Liu1912.CurveExamples.finite_double

#check Liu1912.CurveExamples.surjective_double
#print axioms Liu1912.CurveExamples.surjective_double

#check Liu1912.CurveExamples.two_points
#print axioms Liu1912.CurveExamples.two_points

#check Liu1912.CurveExamples.D4_inverse_error
#print axioms Liu1912.CurveExamples.D4_inverse_error

#check Liu1912.CurveExamples.E6_inverse_error
#print axioms Liu1912.CurveExamples.E6_inverse_error

#check Liu1912.CurveExamples.finite_precision
#print axioms Liu1912.CurveExamples.finite_precision

#check Liu1912.CurveExamples.distinct_readings
#print axioms Liu1912.CurveExamples.distinct_readings

#check Liu1912.CurveExamples.no_surj_fixed
#print axioms Liu1912.CurveExamples.no_surj_fixed

#check Liu1912.CurveFibre.one_bad_coordinate
#print axioms Liu1912.CurveFibre.one_bad_coordinate

#check Liu1912.CurveFibre.parameter_has_pole
#print axioms Liu1912.CurveFibre.parameter_has_pole

#check Liu1912.CurveFibre.affine_order
#print axioms Liu1912.CurveFibre.affine_order

#check Liu1912.CurveGlobal.Generic
#print axioms Liu1912.CurveGlobal.Generic

#check Liu1912.CurveGlobal.generic_unique
#print axioms Liu1912.CurveGlobal.generic_unique

#check Liu1912.CurveGlobal.identify_ramified
#print axioms Liu1912.CurveGlobal.identify_ramified

#check Liu1912.CurveGlobal.identify_ordinary
#print axioms Liu1912.CurveGlobal.identify_ordinary

#check Liu1912.CurveScheme.identify_preimage
#print axioms Liu1912.CurveScheme.identify_preimage

#check Liu1912.CurveScheme.regular_cover_from_dense_open
#print axioms Liu1912.CurveScheme.regular_cover_from_dense_open

#check Liu1912.CurveGlobal.genericPull_point
#print axioms Liu1912.CurveGlobal.genericPull_point

#check Liu1912.CurveGlobal.expansion_pull
#print axioms Liu1912.CurveGlobal.expansion_pull

#check Liu1912.CurveGlobal.expansion_change
#print axioms Liu1912.CurveGlobal.expansion_change

#check Liu1912.CurveGlobal.tensor_germ
#print axioms Liu1912.CurveGlobal.tensor_germ

#check Liu1912.CurveGlobal.ramified_germ
#print axioms Liu1912.CurveGlobal.ramified_germ

#check Liu1912.CurveGlobal.ordinary_germ
#print axioms Liu1912.CurveGlobal.ordinary_germ

#check Liu1912.CurveScheme.ComplexDisc.unique
#print axioms Liu1912.CurveScheme.ComplexDisc.unique

#check Liu1912.CurveScheme.changeAbove
#print axioms Liu1912.CurveScheme.changeAbove

#check Liu1912.CurveScheme.changeAbove_pull
#print axioms Liu1912.CurveScheme.changeAbove_pull

#check Liu1912.CurveScheme.changeAbove_base
#print axioms Liu1912.CurveScheme.changeAbove_base

#check Liu1912.CurveScheme.changeAbove_ramified
#print axioms Liu1912.CurveScheme.changeAbove_ramified

#check Liu1912.CurveScheme.changeAbove_ordinary
#print axioms Liu1912.CurveScheme.changeAbove_ordinary

#check Liu1912.CurveFibre.rebase
#print axioms Liu1912.CurveFibre.rebase

#check Liu1912.CurveQuotient.Presentation.atBase
#print axioms Liu1912.CurveQuotient.Presentation.atBase

#check Liu1912.CurveQuotient.Presentation.atBase_regular
#print axioms Liu1912.CurveQuotient.Presentation.atBase_regular

#check Liu1912.CurveQuotient.Presentation.move
#print axioms Liu1912.CurveQuotient.Presentation.move

#check Liu1912.CurveQuotient.Presentation.move_order
#print axioms Liu1912.CurveQuotient.Presentation.move_order

#check Liu1912.CurveQuotient.Presentation.sign
#print axioms Liu1912.CurveQuotient.Presentation.sign

#check Liu1912.CurveQuotient.Presentation.no_sign
#print axioms Liu1912.CurveQuotient.Presentation.no_sign

#check Liu1912.CurveFibre.includeUnits
#print axioms Liu1912.CurveFibre.includeUnits

#check Liu1912.CurveFibre.regularUnits
#print axioms Liu1912.CurveFibre.regularUnits

#check Liu1912.CurveFibre.mem_regularUnits
#print axioms Liu1912.CurveFibre.mem_regularUnits

#check Liu1912.CurveFibre.divisorMap
#print axioms Liu1912.CurveFibre.divisorMap

#check Liu1912.CurveFibre.divisorMap_onto
#print axioms Liu1912.CurveFibre.divisorMap_onto

#check Liu1912.CurveFibre.divisorMap_ker
#print axioms Liu1912.CurveFibre.divisorMap_ker

#check Liu1912.CurveFibre.moduloUnits
#print axioms Liu1912.CurveFibre.moduloUnits

#check Liu1912.CurveFibre.moduloUnits_apply
#print axioms Liu1912.CurveFibre.moduloUnits_apply

#check Liu1912.CurveFibre.moduloUnits_independent
#print axioms Liu1912.CurveFibre.moduloUnits_independent

#check Liu1912.CurveFibre.same_divisor
#print axioms Liu1912.CurveFibre.same_divisor

#check Liu1912.CurveScheme.RegularPart.ramified_comparison
#print axioms Liu1912.CurveScheme.RegularPart.ramified_comparison

#check Liu1912.CurveScheme.RegularPart.ordinary_comparison
#print axioms Liu1912.CurveScheme.RegularPart.ordinary_comparison

#check Liu1912.CurveScheme.minimal_mem_dense_open
#print axioms Liu1912.CurveScheme.minimal_mem_dense_open

#check Liu1912.CurveScheme.dimension_ring_of_dense_open
#print axioms Liu1912.CurveScheme.dimension_ring_of_dense_open

#check Liu1912.CurveScheme.dimension_iff_specializes
#print axioms Liu1912.CurveScheme.dimension_iff_specializes

#check Liu1912.CurveScheme.dimension_of_quasi_finite
#print axioms Liu1912.CurveScheme.dimension_of_quasi_finite

#check Liu1912.CurveScheme.closed_of_strict_specialization
#print axioms Liu1912.CurveScheme.closed_of_strict_specialization

#check Liu1912.CurveScheme.dimension_of_dense_open
#print axioms Liu1912.CurveScheme.dimension_of_dense_open

#check Liu1912.CurveScheme.valuation_ring_stalk
#print axioms Liu1912.CurveScheme.valuation_ring_stalk

#check Liu1912.CurveScheme.generic_from_stalk
#print axioms Liu1912.CurveScheme.generic_from_stalk

#check Liu1912.CurveScheme.mem_domain_of_valuation
#print axioms Liu1912.CurveScheme.mem_domain_of_valuation

#check Liu1912.CurveScheme.extend_dense_to_proper
#print axioms Liu1912.CurveScheme.extend_dense_to_proper

#check Liu1912.CurveScheme.extend_dense_model
#print axioms Liu1912.CurveScheme.extend_dense_model

#check Liu1912.CurveScheme.model_projection
#print axioms Liu1912.CurveScheme.model_projection

#check Liu1912.CurveScheme.projection_of_dense_cover
#print axioms Liu1912.CurveScheme.projection_of_dense_cover

#check Liu1912.CurveScheme.Boundary.identity_extension
#print axioms Liu1912.CurveScheme.Boundary.identity_extension

#check Liu1912.CurveScheme.Boundary.conjugation_no_extension
#print axioms Liu1912.CurveScheme.Boundary.conjugation_no_extension

#check Liu1912.CurveQuotient.Presentation.induces_iff
#print axioms Liu1912.CurveQuotient.Presentation.induces_iff

#check Liu1912.CurveQuotient.Presentation.reindexed_onto
#print axioms Liu1912.CurveQuotient.Presentation.reindexed_onto

#check Liu1912.CurveQuotient.Presentation.scalars
#print axioms Liu1912.CurveQuotient.Presentation.scalars

#check Liu1912.CurveQuotient.Presentation.ramified_scalars
#print axioms Liu1912.CurveQuotient.Presentation.ramified_scalars

#check Liu1912.CurveQuotient.Presentation.ordinary_scalars
#print axioms Liu1912.CurveQuotient.Presentation.ordinary_scalars

#check Liu1912.CurveFibre.invert_completed
#print axioms Liu1912.CurveFibre.invert_completed

#check Liu1912.CurveQuotient.Presentation.unobserved
#print axioms Liu1912.CurveQuotient.Presentation.unobserved

#check Liu1912.CurveScheme.model_of_open
#print axioms Liu1912.CurveScheme.model_of_open

#check Liu1912.CurveScheme.parameters_from_open
#print axioms Liu1912.CurveScheme.parameters_from_open

#check Liu1912.CurveScheme.formalDisc
#print axioms Liu1912.CurveScheme.formalDisc

#check Liu1912.CurveScheme.puncturedDisc
#print axioms Liu1912.CurveScheme.puncturedDisc

#check Liu1912.CurveScheme.formalDisc_closed
#print axioms Liu1912.CurveScheme.formalDisc_closed

#check Liu1912.CurveScheme.formalDisc_map
#print axioms Liu1912.CurveScheme.formalDisc_map

#check Liu1912.CurveScheme.puncturedDisc_map
#print axioms Liu1912.CurveScheme.puncturedDisc_map

#check Liu1912.CurveScheme.puncturedDisc_generic
#print axioms Liu1912.CurveScheme.puncturedDisc_generic

#check Liu1912.CurveScheme.puncturedDisc_apply
#print axioms Liu1912.CurveScheme.puncturedDisc_apply

#check Liu1912.CurveScheme.puncturedDisc_lift
#print axioms Liu1912.CurveScheme.puncturedDisc_lift

#check Liu1912.CurveScheme.ComplexDisc.formal_over
#print axioms Liu1912.CurveScheme.ComplexDisc.formal_over

#check Liu1912.CurveScheme.ComplexDisc.punctured_over
#print axioms Liu1912.CurveScheme.ComplexDisc.punctured_over

#check Liu1912.CurveScheme.formalDisc_excluded
#print axioms Liu1912.CurveScheme.formalDisc_excluded

#check Liu1912.CurveScheme.basePoint
#print axioms Liu1912.CurveScheme.basePoint

#check Liu1912.CurveScheme.conjugation
#print axioms Liu1912.CurveScheme.conjugation

#check Liu1912.CurveScheme.conjugation_over
#print axioms Liu1912.CurveScheme.conjugation_over

#check Liu1912.CurveScheme.basePoint_pull
#print axioms Liu1912.CurveScheme.basePoint_pull

#check Liu1912.CurveScheme.formalDisc_lift
#print axioms Liu1912.CurveScheme.formalDisc_lift

#check Liu1912.CurveScheme.OrdinaryChart.over
#print axioms Liu1912.CurveScheme.OrdinaryChart.over

#check Liu1912.CurveScheme.OrdinaryChart.punctured
#print axioms Liu1912.CurveScheme.OrdinaryChart.punctured

#check Liu1912.CurveScheme.BranchChart.punctured
#print axioms Liu1912.CurveScheme.BranchChart.punctured

#check Liu1912.CurveScheme.BranchChart.conjugate
#print axioms Liu1912.CurveScheme.BranchChart.conjugate

#check Liu1912.CurveScheme.outside
#print axioms Liu1912.CurveScheme.outside

#check Liu1912.CurveScheme.BranchChart.open_point
#print axioms Liu1912.CurveScheme.BranchChart.open_point

#check Liu1912.CurveScheme.OrdinaryChart.open_point
#print axioms Liu1912.CurveScheme.OrdinaryChart.open_point

#check Liu1912.CurveScheme.finite_of_regular_orbit
#print axioms Liu1912.CurveScheme.finite_of_regular_orbit

#check Liu1912.CurveScheme.open_points
#print axioms Liu1912.CurveScheme.open_points

#check Liu1912.Table.reflection_of_conjugate
#print axioms Liu1912.Table.reflection_of_conjugate

#check Liu1912.Table.IsReflection
#print axioms Liu1912.Table.IsReflection

#check Liu1912.Table.branch_of_reflection
#print axioms Liu1912.Table.branch_of_reflection

#check Liu1912.Curve.extend_integral
#print axioms Liu1912.Curve.extend_integral

#check Liu1912.Curve.centre_lies
#print axioms Liu1912.Curve.centre_lies

#check Liu1912.Curve.centre_bound
#print axioms Liu1912.Curve.centre_bound

#check Liu1912.Curve.small_stabilizer
#print axioms Liu1912.Curve.small_stabilizer

#check Liu1912.Curve.move_stabilizer
#print axioms Liu1912.Curve.move_stabilizer

#check Liu1912.Curve.fixes_centre
#print axioms Liu1912.Curve.fixes_centre

#check Liu1912.Curve.specialize_quadratic
#print axioms Liu1912.Curve.specialize_quadratic

#check Liu1912.Curve.disc_complete
#print axioms Liu1912.Curve.disc_complete

#check Liu1912.Curve.extend_disc
#print axioms Liu1912.Curve.extend_disc

#check Liu1912.Curve.extend_over_base
#print axioms Liu1912.Curve.extend_over_base

#check Liu1912.Curve.realize_point
#print axioms Liu1912.Curve.realize_point

#check Liu1912.Curve.point_chart
#print axioms Liu1912.Curve.point_chart

#check Liu1912.CurveGlobal.puncture_dominant
#print axioms Liu1912.CurveGlobal.puncture_dominant

#check Liu1912.CurveGlobal.centre_unique
#print axioms Liu1912.CurveGlobal.centre_unique

#check Liu1912.CurveGlobal.complete_ext
#print axioms Liu1912.CurveGlobal.complete_ext

#check Liu1912.CurveGlobal.expansion_injective
#print axioms Liu1912.CurveGlobal.expansion_injective

#check Liu1912.CurveGlobal.completed_of_expansion
#print axioms Liu1912.CurveGlobal.completed_of_expansion

#check Liu1912.CurveScheme.specialize_point
#print axioms Liu1912.CurveScheme.specialize_point

#check Liu1912.CurveScheme.QuadraticPoint
#print axioms Liu1912.CurveScheme.QuadraticPoint

#check Liu1912.CurveScheme.to_quadratic_point
#print axioms Liu1912.CurveScheme.to_quadratic_point

#check Liu1912.CurveScheme.quadratic_point_iff
#print axioms Liu1912.CurveScheme.quadratic_point_iff

#check Liu1912.CurveScheme.fieldPoint
#print axioms Liu1912.CurveScheme.fieldPoint

#check Liu1912.CurveScheme.fieldPoint_injective
#print axioms Liu1912.CurveScheme.fieldPoint_injective

#check Liu1912.CurveScheme.fieldPoint_of_generic
#print axioms Liu1912.CurveScheme.fieldPoint_of_generic

#check Liu1912.CurveScheme.fieldPoint_pre
#print axioms Liu1912.CurveScheme.fieldPoint_pre

#check Liu1912.CurveScheme.stalk_spec
#print axioms Liu1912.CurveScheme.stalk_spec

#check Liu1912.CurveScheme.fieldPoint_post
#print axioms Liu1912.CurveScheme.fieldPoint_post

#check Liu1912.CurveScheme.quadraticPoint_iff_arrows
#print axioms Liu1912.CurveScheme.quadraticPoint_iff_arrows

#check Liu1912.CurveScheme.over_generic
#print axioms Liu1912.CurveScheme.over_generic

#check Liu1912.CurveScheme.recover_open_point
#print axioms Liu1912.CurveScheme.recover_open_point

#check Liu1912.CurveScheme.unique_change
#print axioms Liu1912.CurveScheme.unique_change

#check Liu1912.CurveScheme.descend_point
#print axioms Liu1912.CurveScheme.descend_point

#check Liu1912.CurveScheme.geometric_lift
#print axioms Liu1912.CurveScheme.geometric_lift

#check Liu1912.CurveScheme.geometric_orbit
#print axioms Liu1912.CurveScheme.geometric_orbit

#check Liu1912.Quadratic.evenOdd
#print axioms Liu1912.Quadratic.evenOdd

#check Liu1912.Quadratic.evenOdd_bijective
#print axioms Liu1912.Quadratic.evenOdd_bijective

#check Liu1912.Quadratic.quadratic
#print axioms Liu1912.Quadratic.quadratic

#check Liu1912.Quadratic.charZero_L
#print axioms Liu1912.Quadratic.charZero_L

#check Liu1912.Quadratic.charZero_K
#print axioms Liu1912.Quadratic.charZero_K

#check Liu1912.Quadratic.quadratic_galois
#print axioms Liu1912.Quadratic.quadratic_galois

#check Liu1912.Quadratic.galois_elements
#print axioms Liu1912.Quadratic.galois_elements

#check Liu1912.CurveScheme.generic_triangle
#print axioms Liu1912.CurveScheme.generic_triangle

#check Liu1912.CurveScheme.generic_label
#print axioms Liu1912.CurveScheme.generic_label

#check Liu1912.CurveScheme.generic_label_move
#print axioms Liu1912.CurveScheme.generic_label_move

#check Liu1912.CurveScheme.LabelEquivariant
#print axioms Liu1912.CurveScheme.LabelEquivariant

#check Liu1912.CurveScheme.label_detects_deck
#print axioms Liu1912.CurveScheme.label_detects_deck

#check Liu1912.CurveScheme.closure_tower
#print axioms Liu1912.CurveScheme.closure_tower

#check Liu1912.CurveScheme.closure_instance
#print axioms Liu1912.CurveScheme.closure_instance

#check Liu1912.CurveScheme.quadratic_point_of_labels
#print axioms Liu1912.CurveScheme.quadratic_point_of_labels

#check Liu1912.Table.Diagram
#print axioms Liu1912.Table.Diagram

#check Liu1912.Table.Diagram.transport
#print axioms Liu1912.Table.Diagram.transport

#check Liu1912.Table.Move.transport
#print axioms Liu1912.Table.Move.transport

#check Liu1912.Table.diagram_id
#print axioms Liu1912.Table.diagram_id

#check Liu1912.Table.triality_transposition
#print axioms Liu1912.Table.triality_transposition

#check Liu1912.Table.move_reflection
#print axioms Liu1912.Table.move_reflection

#check Liu1912.Table.nontrivial_reflection
#print axioms Liu1912.Table.nontrivial_reflection

#check Liu1912.Table.faithful_of_lattice
#print axioms Liu1912.Table.faithful_of_lattice

#check Liu1912.Table.move_of_generators
#print axioms Liu1912.Table.move_of_generators

#check Liu1912.Table.Paths
#print axioms Liu1912.Table.Paths

#check Liu1912.Table.paths_D4
#print axioms Liu1912.Table.paths_D4

#check Liu1912.Table.paths_E6
#print axioms Liu1912.Table.paths_E6

#check Liu1912.Table.simple_path
#print axioms Liu1912.Table.simple_path

#check Liu1912.Table.reflection_path
#print axioms Liu1912.Table.reflection_path

#check Liu1912.Table.conjugate_to_label
#print axioms Liu1912.Table.conjugate_to_label

#check Liu1912.Table.reflection_iff
#print axioms Liu1912.Table.reflection_iff

#check Liu1912.CurveScheme.pointAction
#print axioms Liu1912.CurveScheme.pointAction

#check Liu1912.CurveScheme.ExactInertia
#print axioms Liu1912.CurveScheme.ExactInertia

#check Liu1912.CurveScheme.ExactInertia.move
#print axioms Liu1912.CurveScheme.ExactInertia.move

#check Liu1912.CurveScheme.ExactInertia.square
#print axioms Liu1912.CurveScheme.ExactInertia.square

#check Liu1912.CurveScheme.OneReflection
#print axioms Liu1912.CurveScheme.OneReflection

#check Liu1912.CurveScheme.AllReflections
#print axioms Liu1912.CurveScheme.AllReflections

#check Liu1912.CurveScheme.all_occur
#print axioms Liu1912.CurveScheme.all_occur

#check Liu1912.CurveScheme.all_of_one
#print axioms Liu1912.CurveScheme.all_of_one

#check Liu1912.CurveScheme.ReflectedLabels
#print axioms Liu1912.CurveScheme.ReflectedLabels

#check Liu1912.CurveScheme.split_of_lifts
#print axioms Liu1912.CurveScheme.split_of_lifts

#check Liu1912.CurveScheme.point_of_reflected_labels
#print axioms Liu1912.CurveScheme.point_of_reflected_labels

#check Liu1912.CurveScheme.one_of_reflected_labels
#print axioms Liu1912.CurveScheme.one_of_reflected_labels

#check Liu1912.CurveScheme.Marking
#print axioms Liu1912.CurveScheme.Marking

#check Liu1912.CurveScheme.Marking.transitive
#print axioms Liu1912.CurveScheme.Marking.transitive

#check Liu1912.CurveScheme.Marking.moves
#print axioms Liu1912.CurveScheme.Marking.moves

#check Liu1912.CurveScheme.RegularPart.reflectionInput
#print axioms Liu1912.CurveScheme.RegularPart.reflectionInput

#check Liu1912.CurveScheme.RegularPart.branches_of_labels
#print axioms Liu1912.CurveScheme.RegularPart.branches_of_labels

#check Liu1912.CurveScheme.SourceAt
#print axioms Liu1912.CurveScheme.SourceAt

#check Liu1912.CurveScheme.RegularPart.source_at
#print axioms Liu1912.CurveScheme.RegularPart.source_at

#check Liu1912.CurveScheme.source_from_open
#print axioms Liu1912.CurveScheme.source_from_open

#check Liu1912.CurveScheme.one_generic_iff
#print axioms Liu1912.CurveScheme.one_generic_iff

#check Liu1912.CurveScheme.inertiaSize
#print axioms Liu1912.CurveScheme.inertiaSize

#check Liu1912.CurveScheme.inertiaSize_pos
#print axioms Liu1912.CurveScheme.inertiaSize_pos

#check Liu1912.CurveScheme.tame_parameter
#print axioms Liu1912.CurveScheme.tame_parameter

#check Liu1912.CurveScheme.disc_deck
#print axioms Liu1912.CurveScheme.disc_deck

#check Liu1912.CurveScheme.turn
#print axioms Liu1912.CurveScheme.turn

#check Liu1912.CurveScheme.primitive_turn
#print axioms Liu1912.CurveScheme.primitive_turn

#check Liu1912.CurveScheme.rotation
#print axioms Liu1912.CurveScheme.rotation

#check Liu1912.CurveScheme.rescale_expand
#print axioms Liu1912.CurveScheme.rescale_expand

#check Liu1912.CurveScheme.completed_id
#print axioms Liu1912.CurveScheme.completed_id

#check Liu1912.CurveScheme.period_of_rotation
#print axioms Liu1912.CurveScheme.period_of_rotation

#check Liu1912.CurveScheme.tame_rotation
#print axioms Liu1912.CurveScheme.tame_rotation

#check Liu1912.Cartan.one_cycle
#print axioms Liu1912.Cartan.one_cycle

#check Liu1912.Cartan.root_orders
#print axioms Liu1912.Cartan.root_orders

#check Liu1912.Cartan.order_rescale
#print axioms Liu1912.Cartan.order_rescale

#check Liu1912.Cartan.rotate_coeff
#print axioms Liu1912.Cartan.rotate_coeff

#check Liu1912.Cartan.vanishing_orbit
#print axioms Liu1912.Cartan.vanishing_orbit

#check Liu1912.Cartan.turn_reduce
#print axioms Liu1912.Cartan.turn_reduce

#check Liu1912.Cartan.turn_even
#print axioms Liu1912.Cartan.turn_even

#check Liu1912.Cartan.Positive
#print axioms Liu1912.Cartan.Positive

#check Liu1912.Cartan.Positive.not_neg
#print axioms Liu1912.Cartan.Positive.not_neg

#check Liu1912.Cartan.turn_upper
#print axioms Liu1912.Cartan.turn_upper

#check Liu1912.Cartan.turn_sign
#print axioms Liu1912.Cartan.turn_sign

#check Liu1912.Cartan.turn_next
#print axioms Liu1912.Cartan.turn_next

#check Liu1912.Cartan.wall_signs
#print axioms Liu1912.Cartan.wall_signs

#check Liu1912.Cartan.leading_polygon
#print axioms Liu1912.Cartan.leading_polygon

#check Liu1912.Cartan.sum_positive_ne_zero
#print axioms Liu1912.Cartan.sum_positive_ne_zero

#check Liu1912.Cartan.orbit_sum
#print axioms Liu1912.Cartan.orbit_sum

#check Liu1912.Cartan.fixed_regular
#print axioms Liu1912.Cartan.fixed_regular

#check Liu1912.Cartan.equations
#print axioms Liu1912.Cartan.equations

#check Liu1912.Cartan.space
#print axioms Liu1912.Cartan.space

#check Liu1912.Cartan.Roots
#print axioms Liu1912.Cartan.Roots

#check Liu1912.Cartan.Roots.mem
#print axioms Liu1912.Cartan.Roots.mem

#check Liu1912.Cartan.Roots.inv
#print axioms Liu1912.Cartan.Roots.inv

#check Liu1912.Cartan.Roots.simple_wall
#print axioms Liu1912.Cartan.Roots.simple_wall

#check Liu1912.Cartan.Roots.fixed_base
#print axioms Liu1912.Cartan.Roots.fixed_base

#check Liu1912.Cartan.Roots.fixed_im
#print axioms Liu1912.Cartan.Roots.fixed_im

#check Liu1912.Cartan.Roots.sign_stabilizer
#print axioms Liu1912.Cartan.Roots.sign_stabilizer

#check Liu1912.Cartan.Roots.reflected_turn
#print axioms Liu1912.Cartan.Roots.reflected_turn

#check Liu1912.Cartan.Roots.simple_zero
#print axioms Liu1912.Cartan.Roots.simple_zero

#check Liu1912.Cartan.pair_sum
#print axioms Liu1912.Cartan.pair_sum

#check Liu1912.Cartan.Roots.negative_series
#print axioms Liu1912.Cartan.Roots.negative_series

#check Liu1912.Cartan.Roots.only_pair
#print axioms Liu1912.Cartan.Roots.only_pair

#check Liu1912.Cartan.extend_invariants
#print axioms Liu1912.Cartan.extend_invariants

#check Liu1912.Cartan.cartan_stalk
#print axioms Liu1912.Cartan.cartan_stalk

#check Liu1912.Cartan.cartan_on_open
#print axioms Liu1912.Cartan.cartan_on_open

#check Liu1912.Cartan.invariant_discriminant
#print axioms Liu1912.Cartan.invariant_discriminant

#check Liu1912.Cartan.formal_cartan
#print axioms Liu1912.Cartan.formal_cartan

#check Liu1912.Cartan.equations_map
#print axioms Liu1912.Cartan.equations_map

#check Liu1912.Cartan.coeff_mem
#print axioms Liu1912.Cartan.coeff_mem

#check Liu1912.Cartan.auxiliary_extension
#print axioms Liu1912.Cartan.auxiliary_extension

#check Liu1912.Cartan.auxiliary_kernel
#print axioms Liu1912.Cartan.auxiliary_kernel

#check Liu1912.Cartan.cartan_pair
#print axioms Liu1912.Cartan.cartan_pair

#check Liu1912.Cartan.square_from_open
#print axioms Liu1912.Cartan.square_from_open

#check Liu1912.Cartan.Based.combine
#print axioms Liu1912.Cartan.Based.combine

#check Liu1912.Cartan.Based.combine_single
#print axioms Liu1912.Cartan.Based.combine_single

#check Liu1912.Cartan.Based.relations
#print axioms Liu1912.Cartan.Based.relations

#check Liu1912.Cartan.Based.respects
#print axioms Liu1912.Cartan.Based.respects

#check Liu1912.Cartan.Based.transfers
#print axioms Liu1912.Cartan.Based.transfers

#check Liu1912.Cartan.Based.add
#print axioms Liu1912.Cartan.Based.add

#check Liu1912.Cartan.Based.opposite
#print axioms Liu1912.Cartan.Based.opposite

#check Liu1912.Cartan.Based.formula
#print axioms Liu1912.Cartan.Based.formula

#check Liu1912.Cartan.Based.reindex
#print axioms Liu1912.Cartan.Based.reindex

#check Liu1912.Cartan.Based.stable_simple
#print axioms Liu1912.Cartan.Based.stable_simple

#check Liu1912.Cartan.Based.coordinate_equations
#print axioms Liu1912.Cartan.Based.coordinate_equations

#check Liu1912.Cartan.Based.mirror
#print axioms Liu1912.Cartan.Based.mirror

#check Liu1912.Cartan.Based.mirror_inv
#print axioms Liu1912.Cartan.Based.mirror_inv

#check Liu1912.Cartan.Based.mirror_square
#print axioms Liu1912.Cartan.Based.mirror_square

#check Liu1912.Cartan.Based.mirror_conj
#print axioms Liu1912.Cartan.Based.mirror_conj

#check Liu1912.Cartan.Based.mirror_opposite
#print axioms Liu1912.Cartan.Based.mirror_opposite

#check Liu1912.Cartan.Based.walls
#print axioms Liu1912.Cartan.Based.walls

#check Liu1912.Cartan.Based.reflection
#print axioms Liu1912.Cartan.Based.reflection

#check Liu1912.Cartan.Based.wall_action
#print axioms Liu1912.Cartan.Based.wall_action

#check Liu1912.Cartan.Based.intertwine
#print axioms Liu1912.Cartan.Based.intertwine

#check Liu1912.Cartan.Based.wall_inverse
#print axioms Liu1912.Cartan.Based.wall_inverse

#check Liu1912.Cartan.Based.word
#print axioms Liu1912.Cartan.Based.word

#check Liu1912.Cartan.Based.word_cons
#print axioms Liu1912.Cartan.Based.word_cons

#check Liu1912.Cartan.Based.exists_word
#print axioms Liu1912.Cartan.Based.exists_word

#check Liu1912.Cartan.Based.word_mirror
#print axioms Liu1912.Cartan.Based.word_mirror

#check Liu1912.Cartan.Based.shorten
#print axioms Liu1912.Cartan.Based.shorten

#check Liu1912.Cartan.Based.preserve_positive
#print axioms Liu1912.Cartan.Based.preserve_positive

#check Liu1912.Cartan.Based.real_projection
#print axioms Liu1912.Cartan.Based.real_projection

#check Liu1912.Cartan.Based.positives
#print axioms Liu1912.Cartan.Based.positives

#check Liu1912.Cartan.Based.mem_positives
#print axioms Liu1912.Cartan.Based.mem_positives

#check Liu1912.Cartan.Based.reflected_sum
#print axioms Liu1912.Cartan.Based.reflected_sum

#check Liu1912.Cartan.Based.chamber_test
#print axioms Liu1912.Cartan.Based.chamber_test

#check Liu1912.Cartan.Based.stable
#print axioms Liu1912.Cartan.Based.stable

#check Liu1912.Cartan.Based.chamber
#print axioms Liu1912.Cartan.Based.chamber

#check Liu1912.Cartan.Based.regular_free
#print axioms Liu1912.Cartan.Based.regular_free

#check Liu1912.Cartan.Based.roots
#print axioms Liu1912.Cartan.Based.roots

#check Liu1912.CurveScheme.component_isOpen
#print axioms Liu1912.CurveScheme.component_isOpen

#check Liu1912.CurveScheme.openStabilizer
#print axioms Liu1912.CurveScheme.openStabilizer

#check Liu1912.CurveScheme.mem_openStabilizer_of_move
#print axioms Liu1912.CurveScheme.mem_openStabilizer_of_move

#check Liu1912.CurveScheme.restrict_deck
#print axioms Liu1912.CurveScheme.restrict_deck

#check Liu1912.CurveScheme.component_torsor
#print axioms Liu1912.CurveScheme.component_torsor

#check Liu1912.CurveScheme.connected_of_diagram_kernel
#print axioms Liu1912.CurveScheme.connected_of_diagram_kernel

#check Liu1912.CurveScheme.connected_of_component_generators
#print axioms Liu1912.CurveScheme.connected_of_component_generators

#check Liu1912.CurveScheme.component_open_pair
#print axioms Liu1912.CurveScheme.component_open_pair

#check Liu1912.CurveScheme.component_model_of_open
#print axioms Liu1912.CurveScheme.component_model_of_open

#check Liu1912.CurveScheme.global_of_regular_closed
#print axioms Liu1912.CurveScheme.global_of_regular_closed

#check Liu1912.CurveScheme.isUnit_of_regular_closed
#print axioms Liu1912.CurveScheme.isUnit_of_regular_closed

#check Liu1912.Cartan.exists_root_zero
#print axioms Liu1912.Cartan.exists_root_zero

#check Liu1912.Cartan.point_square
#print axioms Liu1912.Cartan.point_square

#check Liu1912.Cartan.componentField
#print axioms Liu1912.Cartan.componentField

#check Liu1912.Cartan.evaluation
#print axioms Liu1912.Cartan.evaluation

#check Liu1912.Cartan.base_image
#print axioms Liu1912.Cartan.base_image

#check Liu1912.Cartan.base_evaluation
#print axioms Liu1912.Cartan.base_evaluation

#check Liu1912.Cartan.fixed_generic
#print axioms Liu1912.Cartan.fixed_generic

#check Liu1912.Cartan.fixed_component
#print axioms Liu1912.Cartan.fixed_component

#check Liu1912.Cartan.move_evaluation
#print axioms Liu1912.Cartan.move_evaluation

#check Liu1912.Cartan.Frame
#print axioms Liu1912.Cartan.Frame

#check Liu1912.Cartan.Frame.base
#print axioms Liu1912.Cartan.Frame.base

#check Liu1912.Cartan.Frame.overlap
#print axioms Liu1912.Cartan.Frame.overlap

#check Liu1912.Cartan.Frame.above
#print axioms Liu1912.Cartan.Frame.above

#check Liu1912.Cartan.Frame.value
#print axioms Liu1912.Cartan.Frame.value

#check Liu1912.Cartan.Frame.over_value
#print axioms Liu1912.Cartan.Frame.over_value

#check Liu1912.Cartan.Frame.move_value
#print axioms Liu1912.Cartan.Frame.move_value

#check Liu1912.Cartan.Frame.change_value
#print axioms Liu1912.Cartan.Frame.change_value

#check Liu1912.Cartan.read
#print axioms Liu1912.Cartan.read

#check Liu1912.Cartan.read_over
#print axioms Liu1912.Cartan.read_over

#check Liu1912.Cartan.read_move
#print axioms Liu1912.Cartan.read_move

#check Liu1912.Cartan.read_change
#print axioms Liu1912.Cartan.read_change

#check Liu1912.Cartan.generic_lift
#print axioms Liu1912.Cartan.generic_lift

#check Liu1912.Cartan.component_root
#print axioms Liu1912.Cartan.component_root

#check Liu1912.Cartan.image_closed
#print axioms Liu1912.Cartan.image_closed

#check Liu1912.Cartan.fibre_closed
#print axioms Liu1912.Cartan.fibre_closed

#check Liu1912.Cartan.Atlas
#print axioms Liu1912.Cartan.Atlas

#check Liu1912.Cartan.Atlas.parameter
#print axioms Liu1912.Cartan.Atlas.parameter

#check Liu1912.Cartan.Atlas.pulled_zero
#print axioms Liu1912.Cartan.Atlas.pulled_zero

#check Liu1912.Cartan.Atlas.extend
#print axioms Liu1912.Cartan.Atlas.extend

#check Liu1912.Cartan.Atlas.root_zero
#print axioms Liu1912.Cartan.Atlas.root_zero

#check Liu1912.Cartan.Auxiliary
#print axioms Liu1912.Cartan.Auxiliary

#check Liu1912.Cartan.Auxiliary.kernel
#print axioms Liu1912.Cartan.Auxiliary.kernel

#check Liu1912.Cartan.Atlas.reflection
#print axioms Liu1912.Cartan.Atlas.reflection

#check Liu1912.Cartan.connected_of_atlas
#print axioms Liu1912.Cartan.connected_of_atlas

#check Liu1912.Cartan.parameter_of_order
#print axioms Liu1912.Cartan.parameter_of_order

#check Liu1912.Cartan.odd_unit
#print axioms Liu1912.Cartan.odd_unit

#check Liu1912.Cartan.RootAt
#print axioms Liu1912.Cartan.RootAt

#check Liu1912.Cartan.root_parameter
#print axioms Liu1912.Cartan.root_parameter

#check Liu1912.Cartan.AtBranch
#print axioms Liu1912.Cartan.AtBranch

#check Liu1912.Cartan.Atlas.at_branch
#print axioms Liu1912.Cartan.Atlas.at_branch

#check Liu1912.Cartan.AtBranch.inertia
#print axioms Liu1912.Cartan.AtBranch.inertia

#check Liu1912.Cartan.Realized
#print axioms Liu1912.Cartan.Realized

#check Liu1912.Cartan.source_of_connected
#print axioms Liu1912.Cartan.source_of_connected

#check Liu1912.Cartan.source_of_atlas
#print axioms Liu1912.Cartan.source_of_atlas

#check Liu1912.Cartan.Based.full_image
#print axioms Liu1912.Cartan.Based.full_image

#check Liu1912.Cartan.Based.perm_faithful
#print axioms Liu1912.Cartan.Based.perm_faithful

#check Liu1912.Cartan.Based.canonicalInstance
#print axioms Liu1912.Cartan.Based.canonicalInstance

#check Liu1912.Cartan.Based.transpose
#print axioms Liu1912.Cartan.Based.transpose

#check Liu1912.Cartan.Based.coordinates
#print axioms Liu1912.Cartan.Based.coordinates

#check Liu1912.Cartan.Based.actual_coweight_free
#print axioms Liu1912.Cartan.Based.actual_coweight_free

#check Liu1912.Cartan.Based.regular_nonempty
#print axioms Liu1912.Cartan.Based.regular_nonempty

#check Liu1912.Cartan.Based.coordinates_iff
#print axioms Liu1912.Cartan.Based.coordinates_iff

#check Liu1912.Cartan.Based.conjugate_root
#print axioms Liu1912.Cartan.Based.conjugate_root

#check Liu1912.Cartan.Based.weyl_normal
#print axioms Liu1912.Cartan.Based.weyl_normal

#check Liu1912.Cartan.Based.diagramAction
#print axioms Liu1912.Cartan.Based.diagramAction

#check Liu1912.Cartan.Based.GroupOf
#print axioms Liu1912.Cartan.Based.GroupOf

#check Liu1912.Cartan.Based.symmetries
#print axioms Liu1912.Cartan.Based.symmetries

#check Liu1912.Cartan.Based.indices
#print axioms Liu1912.Cartan.Based.indices

#check Liu1912.Cartan.Based.embed
#print axioms Liu1912.Cartan.Based.embed

#check Liu1912.Cartan.Based.diagram
#print axioms Liu1912.Cartan.Based.diagram

#check Liu1912.Cartan.Based.onto
#print axioms Liu1912.Cartan.Based.onto

#check Liu1912.Cartan.Based.restrict_action
#print axioms Liu1912.Cartan.Based.restrict_action

#check Liu1912.Cartan.Based.mirror_index
#print axioms Liu1912.Cartan.Based.mirror_index

#check Liu1912.Cartan.Based.finite_group
#print axioms Liu1912.Cartan.Based.finite_group

#check Liu1912.Cartan.Based.kernel
#print axioms Liu1912.Cartan.Based.kernel

#check Liu1912.Cartan.Based.Functions
#print axioms Liu1912.Cartan.Based.Functions

#check Liu1912.Cartan.Based.linearRoot
#print axioms Liu1912.Cartan.Based.linearRoot

#check Liu1912.Cartan.Based.transport
#print axioms Liu1912.Cartan.Based.transport

#check Liu1912.Cartan.Based.transport_linear
#print axioms Liu1912.Cartan.Based.transport_linear

#check Liu1912.Cartan.Based.transport_one
#print axioms Liu1912.Cartan.Based.transport_one

#check Liu1912.Cartan.Based.transport_mul
#print axioms Liu1912.Cartan.Based.transport_mul

#check Liu1912.Cartan.Based.action
#print axioms Liu1912.Cartan.Based.action

#check Liu1912.Cartan.Based.action_comm
#print axioms Liu1912.Cartan.Based.action_comm

#check Liu1912.Cartan.Based.transport_root
#print axioms Liu1912.Cartan.Based.transport_root

#check Liu1912.Cartan.Based.linear_points
#print axioms Liu1912.Cartan.Based.linear_points

#check Liu1912.Cartan.Based.invariantRing
#print axioms Liu1912.Cartan.Based.invariantRing

#check Liu1912.Cartan.Based.weylRing
#print axioms Liu1912.Cartan.Based.weylRing

#check Liu1912.Cartan.Based.fullRing
#print axioms Liu1912.Cartan.Based.fullRing

#check Liu1912.Cartan.Based.full_le
#print axioms Liu1912.Cartan.Based.full_le

#check Liu1912.Cartan.Based.restrictFull
#print axioms Liu1912.Cartan.Based.restrictFull

#check Liu1912.Cartan.Based.allRoots
#print axioms Liu1912.Cartan.Based.allRoots

#check Liu1912.Cartan.Based.allRoots_fixed
#print axioms Liu1912.Cartan.Based.allRoots_fixed

#check Liu1912.Cartan.Based.weylDisc
#print axioms Liu1912.Cartan.Based.weylDisc

#check Liu1912.Cartan.Based.disc
#print axioms Liu1912.Cartan.Based.disc

#check Liu1912.Cartan.Based.disc_restrict
#print axioms Liu1912.Cartan.Based.disc_restrict

#check Liu1912.Cartan.Based.disc_product
#print axioms Liu1912.Cartan.Based.disc_product

#check Liu1912.Cartan.Based.integral
#print axioms Liu1912.Cartan.Based.integral

#check Liu1912.Cartan.Based.equivariant
#print axioms Liu1912.Cartan.Based.equivariant

#check Liu1912.Cartan.Based.linear_equations
#print axioms Liu1912.Cartan.Based.linear_equations

#check Liu1912.Cartan.Auxiliary.domain
#print axioms Liu1912.Cartan.Auxiliary.domain

#check Liu1912.Cartan.Auxiliary.pull
#print axioms Liu1912.Cartan.Auxiliary.pull

#check Liu1912.Cartan.Auxiliary.pull_over
#print axioms Liu1912.Cartan.Auxiliary.pull_over

#check Liu1912.Cartan.Auxiliary.pull_move
#print axioms Liu1912.Cartan.Auxiliary.pull_move

#check Liu1912.Cartan.Auxiliary.pull_injective
#print axioms Liu1912.Cartan.Auxiliary.pull_injective

#check Liu1912.Cartan.factor_injective
#print axioms Liu1912.Cartan.factor_injective

#check Liu1912.Cartan.Auxiliary.detect
#print axioms Liu1912.Cartan.Auxiliary.detect

#check Liu1912.Cartan.Auxiliary.descend
#print axioms Liu1912.Cartan.Auxiliary.descend

#check Liu1912.Cartan.Based.cartanForm
#print axioms Liu1912.Cartan.Based.cartanForm

#check Liu1912.Cartan.Based.cartanPoint
#print axioms Liu1912.Cartan.Based.cartanPoint

#check Liu1912.Cartan.Based.eval_form
#print axioms Liu1912.Cartan.Based.eval_form

#check Liu1912.Cartan.Based.eval_root
#print axioms Liu1912.Cartan.Based.eval_root

#check Liu1912.Cartan.Based.eval_discriminant
#print axioms Liu1912.Cartan.Based.eval_discriminant

#check Liu1912.Cartan.Based.point_natural
#print axioms Liu1912.Cartan.Based.point_natural

#check Liu1912.Cartan.same_point
#print axioms Liu1912.Cartan.same_point

#check Liu1912.Cartan.joint_branch
#print axioms Liu1912.Cartan.joint_branch

#check Liu1912.Cartan.Based.tensors
#print axioms Liu1912.Cartan.Based.tensors

#check Liu1912.Cartan.Based.sectionMap
#print axioms Liu1912.Cartan.Based.sectionMap

#check Liu1912.Cartan.Based.evaluate
#print axioms Liu1912.Cartan.Based.evaluate

#check Liu1912.Cartan.Based.section_linear
#print axioms Liu1912.Cartan.Based.section_linear

#check Liu1912.Cartan.Based.deck_constants
#print axioms Liu1912.Cartan.Based.deck_constants

#check Liu1912.Cartan.Based.section_move
#print axioms Liu1912.Cartan.Based.section_move

#check Liu1912.Cartan.Based.characteristic
#print axioms Liu1912.Cartan.Based.characteristic

#check Liu1912.Cartan.Based.Pair
#print axioms Liu1912.Cartan.Based.Pair

#check Liu1912.Cartan.Based.Pair.fullValue
#print axioms Liu1912.Cartan.Based.Pair.fullValue

#check Liu1912.Cartan.Based.Pair.full_over
#print axioms Liu1912.Cartan.Based.Pair.full_over

#check Liu1912.Cartan.Based.Pair.fixed
#print axioms Liu1912.Cartan.Based.Pair.fixed

#check Liu1912.Cartan.Based.Pair.descends
#print axioms Liu1912.Cartan.Based.Pair.descends

#check Liu1912.Cartan.Based.Pair.toFrame
#print axioms Liu1912.Cartan.Based.Pair.toFrame

#check Liu1912.Cartan.Based.Pair.toFrame_disc
#print axioms Liu1912.Cartan.Based.Pair.toFrame_disc

#check Liu1912.Cartan.Based.spans_maximal
#print axioms Liu1912.Cartan.Based.spans_maximal

#check Liu1912.Cartan.Based.Pair.germ
#print axioms Liu1912.Cartan.Based.Pair.germ

#check Liu1912.Cartan.Based.overlapPull
#print axioms Liu1912.Cartan.Based.overlapPull

#check Liu1912.Cartan.Based.Pair.change
#print axioms Liu1912.Cartan.Based.Pair.change

#check Liu1912.Cartan.Based.Family
#print axioms Liu1912.Cartan.Based.Family

#check Liu1912.Cartan.Based.Pair.overlap
#print axioms Liu1912.Cartan.Based.Pair.overlap

#check Liu1912.Cartan.Based.Family.atlas
#print axioms Liu1912.Cartan.Based.Family.atlas

#check Liu1912.Cartan.Based.curves
#print axioms Liu1912.Cartan.Based.curves

#check Liu1912.Cartan.Based.deck_over
#print axioms Liu1912.Cartan.Based.deck_over

#check Liu1912.Cartan.Based.source_of_pairs
#print axioms Liu1912.Cartan.Based.source_of_pairs

#check Liu1912.Cartan.Based.edge
#print axioms Liu1912.Cartan.Based.edge

#check Liu1912.Cartan.Based.ConnectedEdges
#print axioms Liu1912.Cartan.Based.ConnectedEdges

#check Liu1912.Cartan.Based.transport_simple
#print axioms Liu1912.Cartan.Based.transport_simple

#check Liu1912.Cartan.Based.transport_reflection
#print axioms Liu1912.Cartan.Based.transport_reflection

#check Liu1912.Cartan.Based.conjugate_in_weyl
#print axioms Liu1912.Cartan.Based.conjugate_in_weyl

#check Liu1912.Cartan.choose_above
#print axioms Liu1912.Cartan.choose_above

#check Liu1912.Cartan.choose_inertia
#print axioms Liu1912.Cartan.choose_inertia

#check Liu1912.Cartan.Based.onW
#print axioms Liu1912.Cartan.Based.onW

#check Liu1912.Cartan.Based.Pair.characteristic_move
#print axioms Liu1912.Cartan.Based.Pair.characteristic_move

#check Liu1912.Cartan.Based.Pair.pulled_product
#print axioms Liu1912.Cartan.Based.Pair.pulled_product

#check Liu1912.Cartan.Based.Pair.pulled_product_res
#print axioms Liu1912.Cartan.Based.Pair.pulled_product_res

#check Liu1912.Cartan.Based.Pair.change_discriminant
#print axioms Liu1912.Cartan.Based.Pair.change_discriminant

#check Liu1912.Cartan.Based.frame_unit
#print axioms Liu1912.Cartan.Based.frame_unit

#check Liu1912.Cartan.Based.tensor_transition
#print axioms Liu1912.Cartan.Based.tensor_transition

#check Liu1912.Cartan.Based.DifferentialFrame
#print axioms Liu1912.Cartan.Based.DifferentialFrame

#check Liu1912.Cartan.Based.Pair.same_form
#print axioms Liu1912.Cartan.Based.Pair.same_form

#check Liu1912.Cartan.Based.Pair.change_of_same_form
#print axioms Liu1912.Cartan.Based.Pair.change_of_same_form

#check Liu1912.Cartan.Based.CanonicalFamily
#print axioms Liu1912.Cartan.Based.CanonicalFamily

#check Liu1912.Cartan.Based.CanonicalFamily.family
#print axioms Liu1912.Cartan.Based.CanonicalFamily.family

#check Liu1912.Cartan.SquareOver
#print axioms Liu1912.Cartan.SquareOver

#check Liu1912.Cartan.square_over
#print axioms Liu1912.Cartan.square_over

#check Liu1912.Cartan.Chosen
#print axioms Liu1912.Cartan.Chosen

#check Liu1912.Cartan.Realized.choose
#print axioms Liu1912.Cartan.Realized.choose

#check Liu1912.Cartan.FreeAction.graph
#print axioms Liu1912.Cartan.FreeAction.graph

#check Liu1912.Cartan.FreeAction.graph_tmul
#print axioms Liu1912.Cartan.FreeAction.graph_tmul

#check Liu1912.Cartan.FreeAction.graph_one
#print axioms Liu1912.Cartan.FreeAction.graph_one

#check Liu1912.Cartan.FreeAction.graph_coprime
#print axioms Liu1912.Cartan.FreeAction.graph_coprime

#check Liu1912.Cartan.FreeAction.graph_surjective
#print axioms Liu1912.Cartan.FreeAction.graph_surjective

#check Liu1912.Cartan.FreeAction.exists_trace
#print axioms Liu1912.Cartan.FreeAction.exists_trace

#check Liu1912.Cartan.FreeAction.trace_expansion
#print axioms Liu1912.Cartan.FreeAction.trace_expansion

#check Liu1912.Cartan.FreeAction.finite_projective
#print axioms Liu1912.Cartan.FreeAction.finite_projective

#check Liu1912.Cartan.FreeAction.tensor_expansion
#print axioms Liu1912.Cartan.FreeAction.tensor_expansion

#check Liu1912.Cartan.FreeAction.unramified
#print axioms Liu1912.Cartan.FreeAction.unramified

#check Liu1912.Cartan.FreeAction.finite_etale
#print axioms Liu1912.Cartan.FreeAction.finite_etale

#check Liu1912.Cartan.FreeAction.base_change
#print axioms Liu1912.Cartan.FreeAction.base_change

#check Liu1912.Cartan.Based.difference_top
#print axioms Liu1912.Cartan.Based.difference_top

#check Liu1912.Cartan.Based.free_closed
#print axioms Liu1912.Cartan.Based.free_closed

#check Liu1912.Cartan.Based.free_regular
#print axioms Liu1912.Cartan.Based.free_regular

#check Liu1912.Cartan.Based.PairAlgebra
#print axioms Liu1912.Cartan.Based.PairAlgebra

#check Liu1912.Cartan.Based.commutes_of_fixed
#print axioms Liu1912.Cartan.Based.commutes_of_fixed

#check Liu1912.Cartan.Based.PairAlgebra.invariants
#print axioms Liu1912.Cartan.Based.PairAlgebra.invariants

#check Liu1912.Cartan.Based.pair_invariants
#print axioms Liu1912.Cartan.Based.pair_invariants

#check Liu1912.Cartan.Based.pair_finite_etale
#print axioms Liu1912.Cartan.Based.pair_finite_etale

#check Liu1912.Cartan.Based.Pair.pushout
#print axioms Liu1912.Cartan.Based.Pair.pushout

#check Liu1912.Cartan.Based.Pair.affinePairs
#print axioms Liu1912.Cartan.Based.Pair.affinePairs

#check Liu1912.Cartan.Based.Pair.weylDeck
#print axioms Liu1912.Cartan.Based.Pair.weylDeck

#check Liu1912.Cartan.Based.Pair.weyl_pull
#print axioms Liu1912.Cartan.Based.Pair.weyl_pull

#check Liu1912.Cartan.Based.Pair.weyl_move
#print axioms Liu1912.Cartan.Based.Pair.weyl_move

#check Liu1912.Cartan.Based.Pair.regular
#print axioms Liu1912.Cartan.Based.Pair.regular

#check Liu1912.Cartan.Based.Pair.weyl_scalar
#print axioms Liu1912.Cartan.Based.Pair.weyl_scalar

#check Liu1912.Cartan.Based.Pair.weyl_invariant
#print axioms Liu1912.Cartan.Based.Pair.weyl_invariant

#check Liu1912.Cartan.Based.Pair.disjoint
#print axioms Liu1912.Cartan.Based.Pair.disjoint

#check Liu1912.Cartan.Based.Pair.aux_etale
#print axioms Liu1912.Cartan.Based.Pair.aux_etale

#check Liu1912.Cartan.Based.Pair.base_etale
#print axioms Liu1912.Cartan.Based.Pair.base_etale

#check Liu1912.Table.entry
#print axioms Liu1912.Table.entry

#check Liu1912.Table.move
#print axioms Liu1912.Table.move

#check Liu1912.Table.binary
#print axioms Liu1912.Table.binary

#check Liu1912.Table.Checked
#print axioms Liu1912.Table.Checked

#check Liu1912.Table.checked_D4
#print axioms Liu1912.Table.checked_D4

#check Liu1912.Table.checked_E6
#print axioms Liu1912.Table.checked_E6

#check Liu1912.Table.swap_D4
#print axioms Liu1912.Table.swap_D4

#check Liu1912.Table.E6_graph
#print axioms Liu1912.Table.E6_graph

#check Liu1912.Table.D4_graph
#print axioms Liu1912.Table.D4_graph

#check Liu1912.Table.D4_flip
#print axioms Liu1912.Table.D4_flip

#check Liu1912.Cartan.Based.Xmin
#print axioms Liu1912.Cartan.Based.Xmin

#check Liu1912.Cartan.Based.Xmin.autAction
#print axioms Liu1912.Cartan.Based.Xmin.autAction

#check Liu1912.Cartan.Based.Xmin.reflect_eval
#print axioms Liu1912.Cartan.Based.Xmin.reflect_eval

#check Liu1912.Cartan.Based.Xmin.reflect_val
#print axioms Liu1912.Cartan.Based.Xmin.reflect_val

#check Liu1912.Cartan.Based.Xmin.simple_ext
#print axioms Liu1912.Cartan.Based.Xmin.simple_ext

#check Liu1912.Cartan.Based.Xmin.finite
#print axioms Liu1912.Cartan.Based.Xmin.finite

#check Liu1912.Cartan.Based.Xmin.weight
#print axioms Liu1912.Cartan.Based.Xmin.weight

#check Liu1912.Cartan.Based.Xmin.simple_value
#print axioms Liu1912.Cartan.Based.Xmin.simple_value

#check Liu1912.Cartan.Based.Xmin.weight_ne
#print axioms Liu1912.Cartan.Based.Xmin.weight_ne

#check Liu1912.Cartan.Based.Xmin.Numbered
#print axioms Liu1912.Cartan.Based.Xmin.Numbered

#check Liu1912.Cartan.Based.Xmin.step_eval
#print axioms Liu1912.Cartan.Based.Xmin.step_eval

#check Liu1912.Cartan.Based.Xmin.reflect_weight
#print axioms Liu1912.Cartan.Based.Xmin.reflect_weight

#check Liu1912.Cartan.Based.Xmin.values
#print axioms Liu1912.Cartan.Based.Xmin.values

#check Liu1912.Cartan.Based.Xmin.letter
#print axioms Liu1912.Cartan.Based.Xmin.letter

#check Liu1912.Cartan.Based.Xmin.letter_injective
#print axioms Liu1912.Cartan.Based.Xmin.letter_injective

#check Liu1912.Cartan.Based.Xmin.word_bound
#print axioms Liu1912.Cartan.Based.Xmin.word_bound

#check Liu1912.Cartan.Based.Xmin.dominant
#print axioms Liu1912.Cartan.Based.Xmin.dominant

#check Liu1912.Cartan.Based.Xmin.letter_surjective
#print axioms Liu1912.Cartan.Based.Xmin.letter_surjective

#check Liu1912.Cartan.Based.Xmin.labels
#print axioms Liu1912.Cartan.Based.Xmin.labels

#check Liu1912.Cartan.Based.Xmin.central_infinite
#print axioms Liu1912.Cartan.Based.Xmin.central_infinite

#check Liu1912.Cartan.Based.Xmin.root_span
#print axioms Liu1912.Cartan.Based.Xmin.root_span

#check Liu1912.Cartan.Based.Xmin.system_of_span
#print axioms Liu1912.Cartan.Based.Xmin.system_of_span

#check Liu1912.Cartan.Based.Xmin.finite_iff
#print axioms Liu1912.Cartan.Based.Xmin.finite_iff

#check Liu1912.Cartan.Based.Xmin.labels_iff
#print axioms Liu1912.Cartan.Based.Xmin.labels_iff

#check Liu1912.Cartan.Based.Xmin.labelAction
#print axioms Liu1912.Cartan.Based.Xmin.labelAction

#check Liu1912.Cartan.Based.Xmin.equivariant
#print axioms Liu1912.Cartan.Based.Xmin.equivariant

#check Liu1912.Cartan.Based.Xmin.evaluation
#print axioms Liu1912.Cartan.Based.Xmin.evaluation

#check Liu1912.Cartan.Based.Xmin.acts
#print axioms Liu1912.Cartan.Based.Xmin.acts

#check Liu1912.Cartan.Based.Xmin.diagram_step
#print axioms Liu1912.Cartan.Based.Xmin.diagram_step

#check Liu1912.Cartan.Based.Xmin.outer
#print axioms Liu1912.Cartan.Based.Xmin.outer

#check Liu1912.Cartan.Based.Xmin.transitive
#print axioms Liu1912.Cartan.Based.Xmin.transitive

#check Liu1912.Cartan.Based.Xmin.swap
#print axioms Liu1912.Cartan.Based.Xmin.swap

#check Liu1912.Cartan.Based.Xmin.Pinned
#print axioms Liu1912.Cartan.Based.Xmin.Pinned

#check Liu1912.Cartan.Based.Xmin.Pinned.nodes
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.nodes

#check Liu1912.Cartan.Based.Xmin.Pinned.index
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.index

#check Liu1912.Cartan.Based.Xmin.Pinned.injective
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.injective

#check Liu1912.Cartan.Based.Xmin.Pinned.one
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.one

#check Liu1912.Cartan.Based.Xmin.Pinned.mul
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.mul

#check Liu1912.Cartan.Based.Xmin.Pinned.faithful_nodes
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.faithful_nodes

#check Liu1912.Cartan.Based.Xmin.Pinned.prime_symmetry
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.prime_symmetry

#check Liu1912.Cartan.Based.Xmin.Pinned.cartan
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.cartan

#check Liu1912.Cartan.Based.Xmin.Pinned.diagram_E6
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.diagram_E6

#check Liu1912.Cartan.Based.Xmin.Pinned.diagram_D4
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.diagram_D4

#check Liu1912.Cartan.Based.Xmin.Pinned.swap_D4
#print axioms Liu1912.Cartan.Based.Xmin.Pinned.swap_D4

#check Liu1912.Cartan.Based.Xmin.Triality.negLabel
#print axioms Liu1912.Cartan.Based.Xmin.Triality.negLabel

#check Liu1912.Cartan.Based.Xmin.Triality.negLabel_value
#print axioms Liu1912.Cartan.Based.Xmin.Triality.negLabel_value

#check Liu1912.Cartan.Based.Xmin.Triality.fixed
#print axioms Liu1912.Cartan.Based.Xmin.Triality.fixed

#check Liu1912.Cartan.Based.Xmin.Triality.odd
#print axioms Liu1912.Cartan.Based.Xmin.Triality.odd

#check Liu1912.Cartan.Based.Xmin.Triality.odd_mul
#print axioms Liu1912.Cartan.Based.Xmin.Triality.odd_mul

#check Liu1912.Cartan.Based.Xmin.Triality.sign
#print axioms Liu1912.Cartan.Based.Xmin.Triality.sign

#check Liu1912.Cartan.Based.Xmin.Triality.sign_one
#print axioms Liu1912.Cartan.Based.Xmin.Triality.sign_one

#check Liu1912.Cartan.Based.Xmin.Triality.sign_mul
#print axioms Liu1912.Cartan.Based.Xmin.Triality.sign_mul

#check Liu1912.Cartan.Based.Xmin.Triality.commutes
#print axioms Liu1912.Cartan.Based.Xmin.Triality.commutes

#check Liu1912.Cartan.Based.Xmin.Triality.alternate
#print axioms Liu1912.Cartan.Based.Xmin.Triality.alternate

#check Liu1912.Cartan.Based.Xmin.Triality.witness
#print axioms Liu1912.Cartan.Based.Xmin.Triality.witness

#check Liu1912.Cartan.Based.EdgePaths
#print axioms Liu1912.Cartan.Based.EdgePaths

#check Liu1912.Cartan.Based.graph_D4
#print axioms Liu1912.Cartan.Based.graph_D4

#check Liu1912.Cartan.Based.graph_E6
#print axioms Liu1912.Cartan.Based.graph_E6

#check Liu1912.Cartan.Based.to_edges
#print axioms Liu1912.Cartan.Based.to_edges

#check Liu1912.Cartan.affine_test
#print axioms Liu1912.Cartan.affine_test

#check Liu1912.Cartan.affine_cover
#print axioms Liu1912.Cartan.affine_cover

#check Liu1912.Cartan.Based.Pair.aux_trans
#print axioms Liu1912.Cartan.Based.Pair.aux_trans

#check Liu1912.Cartan.Based.Pair.aux_free
#print axioms Liu1912.Cartan.Based.Pair.aux_free

#check Liu1912.Cartan.Based.Pair.free
#print axioms Liu1912.Cartan.Based.Pair.free

#check Liu1912.Cartan.Based.Pair.trans
#print axioms Liu1912.Cartan.Based.Pair.trans

#check Liu1912.Cartan.Based.Pair.torsor
#print axioms Liu1912.Cartan.Based.Pair.torsor

#check Liu1912.Cartan.Based.CanonicalFamily.fibreProducts
#print axioms Liu1912.Cartan.Based.CanonicalFamily.fibreProducts

#check Liu1912.Cartan.Based.CanonicalFamily.cover
#print axioms Liu1912.Cartan.Based.CanonicalFamily.cover

#check Liu1912.Cartan.Based.CanonicalFamily.nonempty
#print axioms Liu1912.Cartan.Based.CanonicalFamily.nonempty

#check Liu1912.Cartan.power_zero
#print axioms Liu1912.Cartan.power_zero

#check Liu1912.Cartan.Based.restrict_constants
#print axioms Liu1912.Cartan.Based.restrict_constants

#check Liu1912.Cartan.Based.DifferentialAtlas
#print axioms Liu1912.Cartan.Based.DifferentialAtlas

#check Liu1912.Cartan.Based.DifferentialAtlas.Sections
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.Sections

#check Liu1912.Cartan.Based.DifferentialAtlas.agree
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.agree

#check Liu1912.Cartan.Based.DifferentialAtlas.forms
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.forms

#check Liu1912.Cartan.Based.DifferentialAtlas.genus
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.genus

#check Liu1912.Cartan.Based.DifferentialAtlas.vanishing
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.vanishing

#check Liu1912.Cartan.Based.scalar_transition
#print axioms Liu1912.Cartan.Based.scalar_transition

#check Liu1912.Cartan.Based.CanonicalFamily.differentials
#print axioms Liu1912.Cartan.Based.CanonicalFamily.differentials

#check Liu1912.Cartan.Based.CanonicalFamily.joint_transition
#print axioms Liu1912.Cartan.Based.CanonicalFamily.joint_transition

#check Liu1912.Cartan.Based.generic_transition
#print axioms Liu1912.Cartan.Based.generic_transition

#check Liu1912.Cartan.Based.CanonicalFamily.joint_germ
#print axioms Liu1912.Cartan.Based.CanonicalFamily.joint_germ

#check Liu1912.Cartan.Based.CanonicalFamily.branch
#print axioms Liu1912.Cartan.Based.CanonicalFamily.branch

#check Liu1912.Cartan.Based.differential_base_change
#print axioms Liu1912.Cartan.Based.differential_base_change

#check Liu1912.Cartan.Based.restriction_etale
#print axioms Liu1912.Cartan.Based.restriction_etale

#check Liu1912.Cartan.Based.restriction_tower
#print axioms Liu1912.Cartan.Based.restriction_tower

#check Liu1912.Cartan.Based.DifferentialFrame.of_basis
#print axioms Liu1912.Cartan.Based.DifferentialFrame.of_basis

#check Liu1912.Cartan.Based.sub_constant_nonzero
#print axioms Liu1912.Cartan.Based.sub_constant_nonzero

#check Liu1912.Cartan.Based.height_two_of_two_variables
#print axioms Liu1912.Cartan.Based.height_two_of_two_variables

#check Liu1912.Cartan.Based.one_variable
#print axioms Liu1912.Cartan.Based.one_variable

#check Liu1912.Cartan.Based.local_coordinate
#print axioms Liu1912.Cartan.Based.local_coordinate

#check Liu1912.Cartan.Based.exists_differential_frame
#print axioms Liu1912.Cartan.Based.exists_differential_frame

#check Liu1912.Cartan.Based.has_differential_atlas
#print axioms Liu1912.Cartan.Based.has_differential_atlas

#check Liu1912.Cartan.Based.square_not_frame
#print axioms Liu1912.Cartan.Based.square_not_frame

#check Liu1912.Cartan.Based.homogeneous_rescale
#print axioms Liu1912.Cartan.Based.homogeneous_rescale

#check Liu1912.Cartan.Based.weylDisc_homogeneous
#print axioms Liu1912.Cartan.Based.weylDisc_homogeneous

#check Liu1912.Cartan.Based.Pair.res
#print axioms Liu1912.Cartan.Based.Pair.res

#check Liu1912.Cartan.Based.Pair.res_constant
#print axioms Liu1912.Cartan.Based.Pair.res_constant

#check Liu1912.Cartan.Based.Pair.res_over
#print axioms Liu1912.Cartan.Based.Pair.res_over

#check Liu1912.Cartan.Based.Pair.weighted_change
#print axioms Liu1912.Cartan.Based.Pair.weighted_change

#check Liu1912.CurveScheme.deckGraph
#print axioms Liu1912.CurveScheme.deckGraph

#check Liu1912.CurveScheme.deckGraph_fst
#print axioms Liu1912.CurveScheme.deckGraph_fst

#check Liu1912.CurveScheme.deckGraph_snd
#print axioms Liu1912.CurveScheme.deckGraph_snd

#check Liu1912.CurveScheme.deckGraph_open
#print axioms Liu1912.CurveScheme.deckGraph_open

#check Liu1912.CurveScheme.deckGraph_closed
#print axioms Liu1912.CurveScheme.deckGraph_closed

#check Liu1912.CurveScheme.deckGraph_isIso
#print axioms Liu1912.CurveScheme.deckGraph_isIso

#check Liu1912.Cartan.Based.DifferentialAtlas.ClosedPoint
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.ClosedPoint

#check Liu1912.Cartan.Based.DifferentialAtlas.res
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.res

#check Liu1912.Cartan.Based.DifferentialAtlas.res_res
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.res_res

#check Liu1912.Cartan.Based.DifferentialAtlas.read
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.read

#check Liu1912.Cartan.Based.DifferentialAtlas.read_bijective
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.read_bijective

#check Liu1912.Cartan.Based.DifferentialAtlas.read_restrict
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.read_restrict

#check Liu1912.Cartan.Based.DifferentialAtlas.compatible
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.compatible

#check Liu1912.Cartan.Based.DifferentialAtlas.compatible_of_agree
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.compatible_of_agree

#check Liu1912.Cartan.Based.DifferentialAtlas.cover
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.cover

#check Liu1912.Cartan.Based.DifferentialAtlas.section_on_frame
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.section_on_frame

#check Liu1912.Cartan.Based.DifferentialAtlas.read_ext
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.read_ext

#check Liu1912.Cartan.Based.DifferentialAtlas.compatible.agree
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.compatible.agree

#check Liu1912.Cartan.Based.DifferentialAtlas.compatible.unique
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.compatible.unique

#check Liu1912.Cartan.Based.DifferentialAtlas.compatible.symm
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.compatible.symm

#check Liu1912.Cartan.Based.DifferentialAtlas.exists_compatible
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.exists_compatible

#check Liu1912.Cartan.Based.DifferentialAtlas.formsEquiv
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.formsEquiv

#check Liu1912.Cartan.Based.DifferentialAtlas.genus_eq
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.genus_eq

#check Liu1912.Cartan.Based.DifferentialAtlas.genus_ge_two
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.genus_ge_two

#check Liu1912.Cartan.Based.DifferentialAtlas.genus_ge_two_of_proper
#print axioms Liu1912.Cartan.Based.DifferentialAtlas.genus_ge_two_of_proper

#check Liu1912.Cartan.Based.SourceComparison
#print axioms Liu1912.Cartan.Based.SourceComparison

#check Liu1912.Cartan.Based.source_of_construction
#print axioms Liu1912.Cartan.Based.source_of_construction

#check Liu1912.Cartan.Based.source_D4
#print axioms Liu1912.Cartan.Based.source_D4

#check Liu1912.Cartan.Based.source_E6
#print axioms Liu1912.Cartan.Based.source_E6

#check Liu1912.Cartan.Based.source_triality
#print axioms Liu1912.Cartan.Based.source_triality

#check Liu1912.Cartan.Based.Xmin.Lattice
#print axioms Liu1912.Cartan.Based.Xmin.Lattice

#check Liu1912.Cartan.Based.Xmin.Integral
#print axioms Liu1912.Cartan.Based.Xmin.Integral

#check Liu1912.Cartan.Based.Xmin.roots_ext
#print axioms Liu1912.Cartan.Based.Xmin.roots_ext

#check Liu1912.Cartan.Based.Xmin.realize
#print axioms Liu1912.Cartan.Based.Xmin.realize

#check Liu1912.Cartan.Based.Xmin.realize_simple
#print axioms Liu1912.Cartan.Based.Xmin.realize_simple

#check Liu1912.Cartan.Based.Xmin.realize_eval
#print axioms Liu1912.Cartan.Based.Xmin.realize_eval

#check Liu1912.Cartan.Based.Xmin.realize_root
#print axioms Liu1912.Cartan.Based.Xmin.realize_root

#check Liu1912.Cartan.Based.Xmin.realize_injective
#print axioms Liu1912.Cartan.Based.Xmin.realize_injective

#check Liu1912.Cartan.Based.Xmin.vector_ext
#print axioms Liu1912.Cartan.Based.Xmin.vector_ext

#check Liu1912.Cartan.Based.Xmin.realize_range
#print axioms Liu1912.Cartan.Based.Xmin.realize_range

#check Liu1912.Cartan.Based.Xmin.includeIntegral
#print axioms Liu1912.Cartan.Based.Xmin.includeIntegral

#check Liu1912.Cartan.Based.Xmin.include_bijective
#print axioms Liu1912.Cartan.Based.Xmin.include_bijective

#check Liu1912.Cartan.Based.Xmin.integralEquiv
#print axioms Liu1912.Cartan.Based.Xmin.integralEquiv

#check Liu1912.Cartan.Based.Xmin.realize_coroot
#print axioms Liu1912.Cartan.Based.Xmin.realize_coroot

#check Liu1912.Cartan.Based.Xmin.realize_coroot_lattice
#print axioms Liu1912.Cartan.Based.Xmin.realize_coroot_lattice

#check Liu1912.Cartan.Based.Xmin.rootAction
#print axioms Liu1912.Cartan.Based.Xmin.rootAction

#check Liu1912.Cartan.Based.Xmin.rootAction_apply
#print axioms Liu1912.Cartan.Based.Xmin.rootAction_apply

#check Liu1912.Cartan.Based.Xmin.rootAction_mul
#print axioms Liu1912.Cartan.Based.Xmin.rootAction_mul

#check Liu1912.Cartan.Based.Xmin.rootAction_one
#print axioms Liu1912.Cartan.Based.Xmin.rootAction_one

#check Liu1912.Cartan.Based.Xmin.integralAction
#print axioms Liu1912.Cartan.Based.Xmin.integralAction

#check Liu1912.Cartan.Based.Xmin.integral_smul
#print axioms Liu1912.Cartan.Based.Xmin.integral_smul

#check Liu1912.Cartan.Based.Xmin.integral_equivariant
#print axioms Liu1912.Cartan.Based.Xmin.integral_equivariant

#check Liu1912.Cartan.Based.Xmin.integralLabels
#print axioms Liu1912.Cartan.Based.Xmin.integralLabels

#check Liu1912.Cartan.Based.Xmin.realize_label
#print axioms Liu1912.Cartan.Based.Xmin.realize_label

#check Liu1912.Cartan.Based.Xmin.integral_label
#print axioms Liu1912.Cartan.Based.Xmin.integral_label

#check Liu1912.Cartan.Based.Xmin.integral_label_equivariant
#print axioms Liu1912.Cartan.Based.Xmin.integral_label_equivariant

#check Liu1912.Cartan.Based.Xmin.diagram_all
#print axioms Liu1912.Cartan.Based.Xmin.diagram_all

#check Liu1912.Cartan.Based.Xmin.index_ext
#print axioms Liu1912.Cartan.Based.Xmin.index_ext

#check Liu1912.Cartan.Based.Xmin.lift_diagram
#print axioms Liu1912.Cartan.Based.Xmin.lift_diagram

#check Liu1912.Cartan.Based.Xmin.lift_group
#print axioms Liu1912.Cartan.Based.Xmin.lift_group

#check Liu1912.Cartan.Based.Xmin.lift_labels
#print axioms Liu1912.Cartan.Based.Xmin.lift_labels

#check Liu1912.Cartan.Based.Xmin.row_expand
#print axioms Liu1912.Cartan.Based.Xmin.row_expand

#check Liu1912.Cartan.Based.Xmin.integralValue
#print axioms Liu1912.Cartan.Based.Xmin.integralValue

#check Liu1912.Cartan.Based.Xmin.corootSum
#print axioms Liu1912.Cartan.Based.Xmin.corootSum

#check Liu1912.Cartan.Based.Xmin.scaled_label
#print axioms Liu1912.Cartan.Based.Xmin.scaled_label

#check Liu1912.Cartan.Based.Xmin.scaled_value
#print axioms Liu1912.Cartan.Based.Xmin.scaled_value

#check Liu1912.Cartan.Based.Xmin.corootSum_zero
#print axioms Liu1912.Cartan.Based.Xmin.corootSum_zero

#check Liu1912.Cartan.Based.Xmin.value_zero_iff
#print axioms Liu1912.Cartan.Based.Xmin.value_zero_iff

#check Liu1912.Cartan.Based.Xmin.integral_rel
#print axioms Liu1912.Cartan.Based.Xmin.integral_rel

#check Liu1912.Cartan.Based.Xmin.value
#print axioms Liu1912.Cartan.Based.Xmin.value

#check Liu1912.Cartan.Based.Xmin.translate
#print axioms Liu1912.Cartan.Based.Xmin.translate

#check Liu1912.Cartan.Based.Xmin.relationPrime
#print axioms Liu1912.Cartan.Based.Xmin.relationPrime

#check Liu1912.Cartan.Based.Xmin.integralConclusion
#print axioms Liu1912.Cartan.Based.Xmin.integralConclusion

#check Liu1912.Cartan.Based.Xmin.translate_value
#print axioms Liu1912.Cartan.Based.Xmin.translate_value

#check Liu1912.Cartan.Based.Xmin.upper
#print axioms Liu1912.Cartan.Based.Xmin.upper

#check Liu1912.Cartan.Based.Xmin.rename
#print axioms Liu1912.Cartan.Based.Xmin.rename

#check Liu1912.Cartan.Based.Xmin.rename_surjective
#print axioms Liu1912.Cartan.Based.Xmin.rename_surjective

#check Liu1912.Cartan.Based.Xmin.rename_degree
#print axioms Liu1912.Cartan.Based.Xmin.rename_degree

#check Liu1912.Cartan.Based.Xmin.rename_value
#print axioms Liu1912.Cartan.Based.Xmin.rename_value

#check Liu1912.Cartan.Based.Xmin.rename_zero
#print axioms Liu1912.Cartan.Based.Xmin.rename_zero

#check Liu1912.Cartan.Based.Xmin.translate_rename
#print axioms Liu1912.Cartan.Based.Xmin.translate_rename

#check Liu1912.Cartan.Based.Xmin.realize_move
#print axioms Liu1912.Cartan.Based.Xmin.realize_move

#check Liu1912.Cartan.Based.Xmin.realize_reflection
#print axioms Liu1912.Cartan.Based.Xmin.realize_reflection

#check Liu1912.Cartan.Based.Xmin.lower
#print axioms Liu1912.Cartan.Based.Xmin.lower

#check Liu1912.Cartan.Based.Xmin.integral_result
#print axioms Liu1912.Cartan.Based.Xmin.integral_result

#check Liu1912.Cartan.Based.Xmin.integral_E6
#print axioms Liu1912.Cartan.Based.Xmin.integral_E6

#check Liu1912.Cartan.Based.Xmin.integral_D4
#print axioms Liu1912.Cartan.Based.Xmin.integral_D4

#check Liu1912.CurveQuotient.relabel
#print axioms Liu1912.CurveQuotient.relabel

#check Liu1912.CurveQuotient.relabel_apply
#print axioms Liu1912.CurveQuotient.relabel_apply

#check Liu1912.CurveQuotient.relabel_base
#print axioms Liu1912.CurveQuotient.relabel_base

#check Liu1912.CurveQuotient.relabel_move
#print axioms Liu1912.CurveQuotient.relabel_move

#check Liu1912.CurveQuotient.relabel_desc
#print axioms Liu1912.CurveQuotient.relabel_desc

#check Liu1912.CurveQuotient.relabel_iso
#print axioms Liu1912.CurveQuotient.relabel_iso

#check Liu1912.CurveQuotient.Coequalizer.relabelProjection
#print axioms Liu1912.CurveQuotient.Coequalizer.relabelProjection

#check Liu1912.CurveQuotient.Coequalizer.relabel_diagonal
#print axioms Liu1912.CurveQuotient.Coequalizer.relabel_diagonal

#check Liu1912.CurveQuotient.Coequalizer.relabel_quotient
#print axioms Liu1912.CurveQuotient.Coequalizer.relabel_quotient

#check Liu1912.Cartan.Based.Xmin.natural
#print axioms Liu1912.Cartan.Based.Xmin.natural

#check Liu1912.Cartan.Based.Xmin.integral_quotient
#print axioms Liu1912.Cartan.Based.Xmin.integral_quotient

#check Liu1912.Cartan.Based.Xmin.point
#print axioms Liu1912.Cartan.Based.Xmin.point

#check Liu1912.Cartan.Based.Xmin.integralDivisor
#print axioms Liu1912.Cartan.Based.Xmin.integralDivisor

#check Liu1912.Cartan.Based.Xmin.point_label
#print axioms Liu1912.Cartan.Based.Xmin.point_label

#check Liu1912.Cartan.Based.Xmin.integral_divisor
#print axioms Liu1912.Cartan.Based.Xmin.integral_divisor

#check Liu1912.Cartan.Based.Xmin.integral_rel_image
#print axioms Liu1912.Cartan.Based.Xmin.integral_rel_image

#check Liu1912.Cartan.Based.Xmin.integral_move
#print axioms Liu1912.Cartan.Based.Xmin.integral_move

#check Liu1912.CurveWeilBase.finite_generic
#print axioms Liu1912.CurveWeilBase.finite_generic

#check Liu1912.CurveWeilBase.exists_global
#print axioms Liu1912.CurveWeilBase.exists_global

#check Liu1912.CurveWeilBase.rational_tensor
#print axioms Liu1912.CurveWeilBase.rational_tensor

#check Liu1912.CurveWeilBase.Model.ramified_points
#print axioms Liu1912.CurveWeilBase.Model.ramified_points

#check Liu1912.CurveWeilBase.Model.ramified_coordinate
#print axioms Liu1912.CurveWeilBase.Model.ramified_coordinate

#check Liu1912.CurveWeilBase.ordinary_projection
#print axioms Liu1912.CurveWeilBase.ordinary_projection

#check Liu1912.CurveWeilBase.ordinary_bijective
#print axioms Liu1912.CurveWeilBase.ordinary_bijective

#check Liu1912.CurveWeilBase.field_specializations_miss_nilpotents
#print axioms Liu1912.CurveWeilBase.field_specializations_miss_nilpotents

#check Liu1912.CurveScheme.RegularPart.ramified_global_source
#print axioms Liu1912.CurveScheme.RegularPart.ramified_global_source

#check Liu1912.CurveScheme.RegularPart.ordinary_global_source
#print axioms Liu1912.CurveScheme.RegularPart.ordinary_global_source

#check Liu1912.Cartan.Based.Xmin.integralRead
#print axioms Liu1912.Cartan.Based.Xmin.integralRead

#check Liu1912.Cartan.Based.Xmin.read_label
#print axioms Liu1912.Cartan.Based.Xmin.read_label

#check Liu1912.Cartan.Based.Xmin.IntegralMaps
#print axioms Liu1912.Cartan.Based.Xmin.IntegralMaps

#check Liu1912.Cartan.Based.Xmin.integral_maps
#print axioms Liu1912.Cartan.Based.Xmin.integral_maps

#check Liu1912.Cartan.Based.Xmin.integral_ordinary
#print axioms Liu1912.Cartan.Based.Xmin.integral_ordinary

#check Liu1912.Cartan.Based.Xmin.integral_reflected
#print axioms Liu1912.Cartan.Based.Xmin.integral_reflected

#check Liu1912.CurveTransfer.conditional_bridge
#print axioms Liu1912.CurveTransfer.conditional_bridge

#check Liu1912.CurveTransfer.canonical_tuple
#print axioms Liu1912.CurveTransfer.canonical_tuple

#check Liu1912.CurveTransfer.ordinary_bridge
#print axioms Liu1912.CurveTransfer.ordinary_bridge

#check Liu1912.Cartan.Based.Xmin.integral_conditional
#print axioms Liu1912.Cartan.Based.Xmin.integral_conditional

#check Liu1912.Cartan.Based.Xmin.integral_split
#print axioms Liu1912.Cartan.Based.Xmin.integral_split

#check Liu1912.CurveScheme.weil_at_ramified
#print axioms Liu1912.CurveScheme.weil_at_ramified

#check Liu1912.CurveScheme.weil_at_ordinary
#print axioms Liu1912.CurveScheme.weil_at_ordinary

#check Liu1912.Cartan.Based.Xmin.letters
#print axioms Liu1912.Cartan.Based.Xmin.letters

#check Liu1912.Cartan.Based.Xmin.evaluate_letters
#print axioms Liu1912.Cartan.Based.Xmin.evaluate_letters

#check Liu1912.Cartan.Based.Xmin.span
#print axioms Liu1912.Cartan.Based.Xmin.span

#check Liu1912.Cartan.Based.Xmin.span_D4
#print axioms Liu1912.Cartan.Based.Xmin.span_D4

#check Liu1912.Cartan.Based.Xmin.span_E6
#print axioms Liu1912.Cartan.Based.Xmin.span_E6

#check Liu1912.CurveWeilBase.ordinary_test_at_L
#print axioms Liu1912.CurveWeilBase.ordinary_test_at_L

#check Liu1912.CurveWeilBase.globalOrdinary
#print axioms Liu1912.CurveWeilBase.globalOrdinary

#check Liu1912.CurveControls.two_nonzero
#print axioms Liu1912.CurveControls.two_nonzero

#check Liu1912.CurveControls.not_same_unit
#print axioms Liu1912.CurveControls.not_same_unit

#check Liu1912.CurveControls.odd_higher_order_no_unit
#print axioms Liu1912.CurveControls.odd_higher_order_no_unit

#check Liu1912.CurveControls.non_odd_impossible
#print axioms Liu1912.CurveControls.non_odd_impossible

#check Liu1912.CurveControls.unnormalized_root
#print axioms Liu1912.CurveControls.unnormalized_root

#check Liu1912.CurveControls.invisible_thickening
#print axioms Liu1912.CurveControls.invisible_thickening

#check Liu1912.CurveControls.unequal_swapped
#print axioms Liu1912.CurveControls.unequal_swapped

#check Liu1912.CurveScheme.integral_on_open
#print axioms Liu1912.CurveScheme.integral_on_open

#check Liu1912.CurveScheme.closure_in_field
#print axioms Liu1912.CurveScheme.closure_in_field

#check Liu1912.CurveScheme.nonempty_over_generic
#print axioms Liu1912.CurveScheme.nonempty_over_generic

#check Liu1912.CurveScheme.normalization_chart
#print axioms Liu1912.CurveScheme.normalization_chart

#check Liu1912.CurveScheme.normalization_finite
#print axioms Liu1912.CurveScheme.normalization_finite

#check Liu1912.CurveScheme.normalization_normal
#print axioms Liu1912.CurveScheme.normalization_normal

#check Liu1912.CurveScheme.normalization_open
#print axioms Liu1912.CurveScheme.normalization_open

#check Liu1912.CurveScheme.normalization_field
#print axioms Liu1912.CurveScheme.normalization_field

#check Liu1912.CurveScheme.exists_affine_uniformizer
#print axioms Liu1912.CurveScheme.exists_affine_uniformizer

#check Liu1912.CurveScheme.smoothAt_closed_of_dedekind
#print axioms Liu1912.CurveScheme.smoothAt_closed_of_dedekind

#check Liu1912.CurveScheme.smooth_of_dedekind
#print axioms Liu1912.CurveScheme.smooth_of_dedekind

#check Liu1912.CurveScheme.normal_smooth
#print axioms Liu1912.CurveScheme.normal_smooth

#check Liu1912.CurveScheme.regular_noetherian
#print axioms Liu1912.CurveScheme.regular_noetherian

#check Liu1912.CurveScheme.compactify
#print axioms Liu1912.CurveScheme.compactify

#check Liu1912.Cartan.connected_by_normalization
#print axioms Liu1912.Cartan.connected_by_normalization

#check Liu1912.CurveScheme.smooth_spec_of_dedekind
#print axioms Liu1912.CurveScheme.smooth_spec_of_dedekind

#check Liu1912.CurveScheme.smooth_quotient_of_normal
#print axioms Liu1912.CurveScheme.smooth_quotient_of_normal

#check Liu1912.CurveScheme.smooth_quotient
#print axioms Liu1912.CurveScheme.smooth_quotient

#check Liu1912.CurveScheme.dimension_one_of_surjective
#print axioms Liu1912.CurveScheme.dimension_one_of_surjective

#check Liu1912.CurveScheme.quotient_curve
#print axioms Liu1912.CurveScheme.quotient_curve

#check Liu1912.Cartan.Based.symmetric_finite_type
#print axioms Liu1912.Cartan.Based.symmetric_finite_type

#check Liu1912.Cartan.Based.weyl_finite
#print axioms Liu1912.Cartan.Based.weyl_finite

#check Liu1912.Cartan.Based.PairAlgebra.finite
#print axioms Liu1912.Cartan.Based.PairAlgebra.finite

#check Liu1912.Cartan.Based.compactify_pairs
#print axioms Liu1912.Cartan.Based.compactify_pairs

#check Liu1912.Cartan.Based.FromPairs
#print axioms Liu1912.Cartan.Based.FromPairs

#check Liu1912.Cartan.Based.source_of_open_pairs
#print axioms Liu1912.Cartan.Based.source_of_open_pairs

#check Liu1912.Cartan.Based.PairGlue.Degree
#print axioms Liu1912.Cartan.Based.PairGlue.Degree

#check Liu1912.Cartan.Based.PairGlue.homogeneous_induction
#print axioms Liu1912.Cartan.Based.PairGlue.homogeneous_induction

#check Liu1912.Cartan.Based.PairGlue.transport_degree
#print axioms Liu1912.Cartan.Based.PairGlue.transport_degree

#check Liu1912.Cartan.Based.PairGlue.invariant_ext
#print axioms Liu1912.Cartan.Based.PairGlue.invariant_ext

#check Liu1912.Cartan.Based.PairGlue.sym
#print axioms Liu1912.Cartan.Based.PairGlue.sym

#check Liu1912.Cartan.Based.PairGlue.invRing
#print axioms Liu1912.Cartan.Based.PairGlue.invRing

#check Liu1912.Cartan.Based.PairGlue.inclusion
#print axioms Liu1912.Cartan.Based.PairGlue.inclusion

#check Liu1912.Cartan.Based.PairGlue.lin
#print axioms Liu1912.Cartan.Based.PairGlue.lin

#check Liu1912.Cartan.Based.PairGlue.dilate
#print axioms Liu1912.Cartan.Based.PairGlue.dilate

#check Liu1912.Cartan.Based.PairGlue.dilate_lin
#print axioms Liu1912.Cartan.Based.PairGlue.dilate_lin

#check Liu1912.Cartan.Based.PairGlue.dilate_const
#print axioms Liu1912.Cartan.Based.PairGlue.dilate_const

#check Liu1912.Cartan.Based.PairGlue.dilate_degree
#print axioms Liu1912.Cartan.Based.PairGlue.dilate_degree

#check Liu1912.Cartan.Based.PairGlue.sym_ext
#print axioms Liu1912.Cartan.Based.PairGlue.sym_ext

#check Liu1912.Cartan.Based.PairGlue.dilate_post
#print axioms Liu1912.Cartan.Based.PairGlue.dilate_post

#check Liu1912.Cartan.Based.PairGlue.dilate_one
#print axioms Liu1912.Cartan.Based.PairGlue.dilate_one

#check Liu1912.Cartan.Based.PairGlue.dilate_mul
#print axioms Liu1912.Cartan.Based.PairGlue.dilate_mul

#check Liu1912.Cartan.Based.PairGlue.Weighted
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted

#check Liu1912.Cartan.Based.PairGlue.Weighted.change
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted.change

#check Liu1912.Cartan.Based.PairGlue.Weighted.back
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted.back

#check Liu1912.Cartan.Based.PairGlue.pairRing
#print axioms Liu1912.Cartan.Based.PairGlue.pairRing

#check Liu1912.Cartan.Based.PairGlue.left
#print axioms Liu1912.Cartan.Based.PairGlue.left

#check Liu1912.Cartan.Based.PairGlue.right
#print axioms Liu1912.Cartan.Based.PairGlue.right

#check Liu1912.Cartan.Based.PairGlue.product
#print axioms Liu1912.Cartan.Based.PairGlue.product

#check Liu1912.Cartan.Based.PairGlue.Weighted.restrict
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted.restrict

#check Liu1912.Cartan.Based.PairGlue.Weighted.restrict_left
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted.restrict_left

#check Liu1912.Cartan.Based.PairGlue.Weighted.restrict_right
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted.restrict_right

#check Liu1912.Cartan.Based.PairGlue.Weighted.pushout
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted.pushout

#check Liu1912.Cartan.Based.PairGlue.restrict_id
#print axioms Liu1912.Cartan.Based.PairGlue.restrict_id

#check Liu1912.Cartan.Based.PairGlue.Weighted.restrict_comp
#print axioms Liu1912.Cartan.Based.PairGlue.Weighted.restrict_comp

#check Liu1912.Cartan.Based.PairGlue.transform
#print axioms Liu1912.Cartan.Based.PairGlue.transform

#check Liu1912.Cartan.Based.PairGlue.transform_dilate
#print axioms Liu1912.Cartan.Based.PairGlue.transform_dilate

#check Liu1912.Cartan.Based.PairGlue.Twisted
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted

#check Liu1912.Cartan.Based.PairGlue.Twisted.square
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted.square

#check Liu1912.Cartan.Based.PairGlue.Twisted.lift
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted.lift

#check Liu1912.Cartan.Based.PairGlue.Twisted.lift_left
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted.lift_left

#check Liu1912.Cartan.Based.PairGlue.Twisted.lift_right
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted.lift_right

#check Liu1912.Cartan.Based.PairGlue.Twisted.lift_linear
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted.lift_linear

#check Liu1912.Cartan.Based.PairGlue.lift_id
#print axioms Liu1912.Cartan.Based.PairGlue.lift_id

#check Liu1912.Cartan.Based.PairGlue.Twisted.lift_comp
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted.lift_comp

#check Liu1912.Cartan.Based.PairGlue.Twisted.lift_change
#print axioms Liu1912.Cartan.Based.PairGlue.Twisted.lift_change

#check Liu1912.Cartan.Based.PairGlue.Chart
#print axioms Liu1912.Cartan.Based.PairGlue.Chart

#check Liu1912.Cartan.Based.PairGlue.chartPreorder
#print axioms Liu1912.Cartan.Based.PairGlue.chartPreorder

#check Liu1912.Cartan.Based.PairGlue.Chart.sub
#print axioms Liu1912.Cartan.Based.PairGlue.Chart.sub

#check Liu1912.Cartan.Based.PairGlue.res
#print axioms Liu1912.Cartan.Based.PairGlue.res

#check Liu1912.Cartan.Based.PairGlue.chart_nhds
#print axioms Liu1912.Cartan.Based.PairGlue.chart_nhds

#check Liu1912.Cartan.Based.PairGlue.atlas
#print axioms Liu1912.Cartan.Based.PairGlue.atlas

#check Liu1912.Cartan.Based.PairGlue.atlasDirected
#print axioms Liu1912.Cartan.Based.PairGlue.atlasDirected

#check Liu1912.Cartan.Based.PairGlue.auxRes
#print axioms Liu1912.Cartan.Based.PairGlue.auxRes

#check Liu1912.Cartan.Based.PairGlue.auxSquare
#print axioms Liu1912.Cartan.Based.PairGlue.auxSquare

#check Liu1912.Cartan.Based.PairGlue.auxPullback
#print axioms Liu1912.Cartan.Based.PairGlue.auxPullback

#check Liu1912.Cartan.Based.PairGlue.auxPushout
#print axioms Liu1912.Cartan.Based.PairGlue.auxPushout

#check Liu1912.Cartan.Based.PairGlue.Data
#print axioms Liu1912.Cartan.Based.PairGlue.Data

#check Liu1912.Cartan.Based.PairGlue.Data.diagram
#print axioms Liu1912.Cartan.Based.PairGlue.Data.diagram

#check Liu1912.Cartan.Based.PairGlue.Data.squareBase
#print axioms Liu1912.Cartan.Based.PairGlue.Data.squareBase

#check Liu1912.Cartan.Based.PairGlue.Data.glue
#print axioms Liu1912.Cartan.Based.PairGlue.Data.glue

#check Liu1912.Cartan.Based.PairGlue.Data.total
#print axioms Liu1912.Cartan.Based.PairGlue.Data.total

#check Liu1912.Cartan.Based.PairGlue.Data.glueDirected
#print axioms Liu1912.Cartan.Based.PairGlue.Data.glueDirected

#check Liu1912.Cartan.Based.PairGlue.Data.incl
#print axioms Liu1912.Cartan.Based.PairGlue.Data.incl

#check Liu1912.Cartan.Based.PairGlue.Data.inclOpen
#print axioms Liu1912.Cartan.Based.PairGlue.Data.inclOpen

#check Liu1912.Cartan.Based.PairGlue.Data.proj
#print axioms Liu1912.Cartan.Based.PairGlue.Data.proj

#check Liu1912.Cartan.Based.PairGlue.Data.incl_proj
#print axioms Liu1912.Cartan.Based.PairGlue.Data.incl_proj

#check Liu1912.Cartan.Based.PairGlue.Data.preimage
#print axioms Liu1912.Cartan.Based.PairGlue.Data.preimage

#check Liu1912.Cartan.Based.PairGlue.Data.aff
#print axioms Liu1912.Cartan.Based.PairGlue.Data.aff

#check Liu1912.Cartan.Based.PairGlue.Data.projAffine
#print axioms Liu1912.Cartan.Based.PairGlue.Data.projAffine

#check Liu1912.Cartan.Based.PairGlue.Data.aux
#print axioms Liu1912.Cartan.Based.PairGlue.Data.aux

#check Liu1912.Cartan.Based.PairGlue.Data.incl_aux
#print axioms Liu1912.Cartan.Based.PairGlue.Data.incl_aux

#check Liu1912.Cartan.Based.PairGlue.Data.ext
#print axioms Liu1912.Cartan.Based.PairGlue.Data.ext

#check Liu1912.Cartan.Based.PairGlue.Data.aux_base
#print axioms Liu1912.Cartan.Based.PairGlue.Data.aux_base

#check Liu1912.Cartan.Based.PairGlue.stable
#print axioms Liu1912.Cartan.Based.PairGlue.stable

#check Liu1912.Cartan.Based.PairGlue.Deck
#print axioms Liu1912.Cartan.Based.PairGlue.Deck

#check Liu1912.Cartan.Based.PairGlue.Deck.trans
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.trans

#check Liu1912.Cartan.Based.PairGlue.Deck.move
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.move

#check Liu1912.Cartan.Based.PairGlue.Deck.incl_move
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.incl_move

#check Liu1912.Cartan.Based.PairGlue.Deck.endomorphisms
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.endomorphisms

#check Liu1912.Cartan.Based.PairGlue.Deck.action
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.action

#check Liu1912.Cartan.Based.PairGlue.Deck.incl_action
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.incl_action

#check Liu1912.Cartan.Based.PairGlue.Deck.equivariant
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.equivariant

#check Liu1912.Cartan.Based.PairGlue.Deck.over
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.over

#check Liu1912.Cartan.Based.PairGlue.Data.chartIso
#print axioms Liu1912.Cartan.Based.PairGlue.Data.chartIso

#check Liu1912.Cartan.Based.PairGlue.Data.coord
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coord

#check Liu1912.Cartan.Based.PairGlue.Data.coordIso
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coordIso

#check Liu1912.Cartan.Based.PairGlue.Data.coord_spec
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coord_spec

#check Liu1912.Cartan.Based.PairGlue.Data.incl_res
#print axioms Liu1912.Cartan.Based.PairGlue.Data.incl_res

#check Liu1912.Cartan.Based.PairGlue.Data.coord_res
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coord_res

#check Liu1912.Cartan.Based.PairGlue.Data.over_open
#print axioms Liu1912.Cartan.Based.PairGlue.Data.over_open

#check Liu1912.Cartan.Based.PairGlue.Data.coord_aux
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coord_aux

#check Liu1912.Cartan.Based.PairGlue.Deck.coord_action
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.coord_action

#check Liu1912.Cartan.Based.PairGlue.Data.V
#print axioms Liu1912.Cartan.Based.PairGlue.Data.V

#check Liu1912.Cartan.Based.PairGlue.Data.inclusion
#print axioms Liu1912.Cartan.Based.PairGlue.Data.inclusion

#check Liu1912.Cartan.Based.PairGlue.Data.p
#print axioms Liu1912.Cartan.Based.PairGlue.Data.p

#check Liu1912.Cartan.Based.PairGlue.Data.q
#print axioms Liu1912.Cartan.Based.PairGlue.Data.q

#check Liu1912.Cartan.Based.PairGlue.Data.toZ
#print axioms Liu1912.Cartan.Based.PairGlue.Data.toZ

#check Liu1912.Cartan.Based.PairGlue.Data.over
#print axioms Liu1912.Cartan.Based.PairGlue.Data.over

#check Liu1912.Cartan.Based.PairGlue.Data.toZ_base
#print axioms Liu1912.Cartan.Based.PairGlue.Data.toZ_base

#check Liu1912.Cartan.Based.PairGlue.Data.dom
#print axioms Liu1912.Cartan.Based.PairGlue.Data.dom

#check Liu1912.Cartan.Based.PairGlue.Data.domZ
#print axioms Liu1912.Cartan.Based.PairGlue.Data.domZ

#check Liu1912.Cartan.Based.PairGlue.Data.coeff
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coeff

#check Liu1912.Cartan.Based.PairGlue.Data.aff_open
#print axioms Liu1912.Cartan.Based.PairGlue.Data.aff_open

#check Liu1912.Cartan.Based.PairGlue.Data.coeff_iso
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coeff_iso

#check Liu1912.Cartan.Based.PairGlue.Data.coeff_res
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coeff_res

#check Liu1912.Cartan.Based.PairGlue.Data.coeff_aux
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coeff_aux

#check Liu1912.Cartan.Based.PairGlue.Deck.openEnd
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.openEnd

#check Liu1912.Cartan.Based.PairGlue.Deck.τ
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.τ

#check Liu1912.Cartan.Based.PairGlue.Deck.τ_inclusion
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.τ_inclusion

#check Liu1912.Cartan.Based.PairGlue.Deck.τ_aux
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.τ_aux

#check Liu1912.Cartan.Based.PairGlue.Deck.τ_base
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.τ_base

#check Liu1912.Cartan.Based.PairGlue.Deck.τ_over
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.τ_over

#check Liu1912.Cartan.Based.PairGlue.Deck.coeff_action
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.coeff_action

#check Liu1912.Cartan.Based.PairGlue.Coordinates
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates

#check Liu1912.Cartan.Based.PairGlue.Centers
#print axioms Liu1912.Cartan.Based.PairGlue.Centers

#check Liu1912.Cartan.Based.PairGlue.Coordinates.onWeyl
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.onWeyl

#check Liu1912.Cartan.Based.PairGlue.Data.coeff_base
#print axioms Liu1912.Cartan.Based.PairGlue.Data.coeff_base

#check Liu1912.Cartan.Based.PairGlue.Coordinates.coeff_constant
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.coeff_constant

#check Liu1912.Cartan.Based.PairGlue.Coordinates.polynomial
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.polynomial

#check Liu1912.Cartan.Based.PairGlue.Coordinates.tensor
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.tensor

#check Liu1912.Cartan.Based.PairGlue.Coordinates.section_eq
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.section_eq

#check Liu1912.Cartan.Based.PairGlue.Coordinates.evaluate_eq
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.evaluate_eq

#check Liu1912.Cartan.Based.PairGlue.Coordinates.tensor_move
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.tensor_move

#check Liu1912.Cartan.Based.PairGlue.pairAlgebra_iff
#print axioms Liu1912.Cartan.Based.PairGlue.pairAlgebra_iff

#check Liu1912.Cartan.Based.PairGlue.Coordinates.pushout
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.pushout

#check Liu1912.Cartan.Based.PairGlue.Coordinates.finite
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.finite

#check Liu1912.Cartan.Based.PairGlue.Coordinates.finite_open
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.finite_open

#check Liu1912.Cartan.Based.PairGlue.Coordinates.change_eval
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.change_eval

#check Liu1912.Cartan.Based.PairGlue.Coordinates.overlap
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.overlap

#check Liu1912.Cartan.Based.PairGlue.Deck.auxiliary
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.auxiliary

#check Liu1912.Cartan.Based.PairGlue.Coordinates.over
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.over

#check Liu1912.Cartan.Based.PairGlue.Coordinates.product_open
#print axioms Liu1912.Cartan.Based.PairGlue.Coordinates.product_open

#check Liu1912.Cartan.Based.PairGlue.Centers.pair
#print axioms Liu1912.Cartan.Based.PairGlue.Centers.pair

#check Liu1912.Cartan.Based.PairGlue.Centers.family
#print axioms Liu1912.Cartan.Based.PairGlue.Centers.family

#check Liu1912.Cartan.Based.PairGlue.Centers.fibreProducts
#print axioms Liu1912.Cartan.Based.PairGlue.Centers.fibreProducts

#check Liu1912.Cartan.Based.PairGlue.subframe
#print axioms Liu1912.Cartan.Based.PairGlue.subframe

#check Liu1912.Cartan.Based.PairGlue.ratio_exists
#print axioms Liu1912.Cartan.Based.PairGlue.ratio_exists

#check Liu1912.Cartan.Based.PairGlue.ratio
#print axioms Liu1912.Cartan.Based.PairGlue.ratio

#check Liu1912.Cartan.Based.PairGlue.ratio_spec
#print axioms Liu1912.Cartan.Based.PairGlue.ratio_spec

#check Liu1912.Cartan.Based.PairGlue.ratio_change
#print axioms Liu1912.Cartan.Based.PairGlue.ratio_change

#check Liu1912.Cartan.Based.PairGlue.ratio_id
#print axioms Liu1912.Cartan.Based.PairGlue.ratio_id

#check Liu1912.Cartan.Based.PairGlue.ratio_comp
#print axioms Liu1912.Cartan.Based.PairGlue.ratio_comp

#check Liu1912.Cartan.Based.PairGlue.Section
#print axioms Liu1912.Cartan.Based.PairGlue.Section

#check Liu1912.Cartan.Based.PairGlue.Section.value
#print axioms Liu1912.Cartan.Based.PairGlue.Section.value

#check Liu1912.Cartan.Based.PairGlue.Section.morph
#print axioms Liu1912.Cartan.Based.PairGlue.Section.morph

#check Liu1912.Cartan.Based.PairGlue.Section.scalar
#print axioms Liu1912.Cartan.Based.PairGlue.Section.scalar

#check Liu1912.Cartan.Based.PairGlue.Section.weighted
#print axioms Liu1912.Cartan.Based.PairGlue.Section.weighted

#check Liu1912.Cartan.Based.PairGlue.Section.scalar_id
#print axioms Liu1912.Cartan.Based.PairGlue.Section.scalar_id

#check Liu1912.Cartan.Based.PairGlue.Section.scalar_comp
#print axioms Liu1912.Cartan.Based.PairGlue.Section.scalar_comp

#check Liu1912.Cartan.Based.PairGlue.Section.pull
#print axioms Liu1912.Cartan.Based.PairGlue.Section.pull

#check Liu1912.Cartan.Based.PairGlue.Section.pull_res
#print axioms Liu1912.Cartan.Based.PairGlue.Section.pull_res

#check Liu1912.Cartan.Based.PairGlue.Section.pull_base
#print axioms Liu1912.Cartan.Based.PairGlue.Section.pull_base

#check Liu1912.Cartan.Based.PairGlue.Section.onW_factor
#print axioms Liu1912.Cartan.Based.PairGlue.Section.onW_factor

#check Liu1912.Cartan.Based.PairGlue.Section.twisted
#print axioms Liu1912.Cartan.Based.PairGlue.Section.twisted

#check Liu1912.Cartan.Based.PairGlue.weighted_id
#print axioms Liu1912.Cartan.Based.PairGlue.weighted_id

#check Liu1912.Cartan.Based.PairGlue.weighted_comp
#print axioms Liu1912.Cartan.Based.PairGlue.weighted_comp

#check Liu1912.Cartan.Based.PairGlue.lift_one
#print axioms Liu1912.Cartan.Based.PairGlue.lift_one

#check Liu1912.Cartan.Based.PairGlue.lift_mul
#print axioms Liu1912.Cartan.Based.PairGlue.lift_mul

#check Liu1912.Cartan.Based.PairGlue.Section.data
#print axioms Liu1912.Cartan.Based.PairGlue.Section.data

#check Liu1912.Cartan.Based.PairGlue.Section.action
#print axioms Liu1912.Cartan.Based.PairGlue.Section.action

#check Liu1912.Cartan.Based.PairGlue.Section.coordinates
#print axioms Liu1912.Cartan.Based.PairGlue.Section.coordinates

#check Liu1912.Cartan.Based.PairGlue.Discriminant
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant

#check Liu1912.Cartan.Based.PairGlue.Section.simple
#print axioms Liu1912.Cartan.Based.PairGlue.Section.simple

#check Liu1912.Cartan.Based.PairGlue.Section.has_discriminant
#print axioms Liu1912.Cartan.Based.PairGlue.Section.has_discriminant

#check Liu1912.Cartan.Based.PairGlue.Section.discriminant_unique
#print axioms Liu1912.Cartan.Based.PairGlue.Section.discriminant_unique

#check Liu1912.Cartan.Based.PairGlue.Discriminant.regular
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.regular

#check Liu1912.Cartan.Based.PairGlue.Discriminant.unit_mem
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.unit_mem

#check Liu1912.Cartan.Based.PairGlue.Discriminant.onChart
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.onChart

#check Liu1912.Cartan.Based.PairGlue.Discriminant.chart_pull
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.chart_pull

#check Liu1912.Cartan.Based.PairGlue.Discriminant.transition
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.transition

#check Liu1912.Cartan.Based.PairGlue.Discriminant.regular_iff
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.regular_iff

#check Liu1912.Cartan.Based.PairGlue.Discriminant.nonempty
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.nonempty

#check Liu1912.Cartan.Based.PairGlue.Discriminant.center_exists
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.center_exists

#check Liu1912.Cartan.Based.PairGlue.Discriminant.centers
#print axioms Liu1912.Cartan.Based.PairGlue.Discriminant.centers

#check Liu1912.Cartan.Based.PairGlue.covers
#print axioms Liu1912.Cartan.Based.PairGlue.covers

#check Liu1912.Cartan.Based.PairGlue.GeometricSource
#print axioms Liu1912.Cartan.Based.PairGlue.GeometricSource

#check Liu1912.Cartan.Based.PairGlue.source_of_characteristic
#print axioms Liu1912.Cartan.Based.PairGlue.source_of_characteristic

#check Liu1912.Cartan.Based.PairGlue.characteristic_D4
#print axioms Liu1912.Cartan.Based.PairGlue.characteristic_D4

#check Liu1912.Cartan.Based.PairGlue.characteristic_E6
#print axioms Liu1912.Cartan.Based.PairGlue.characteristic_E6

#check Liu1912.Cartan.Based.PairGlue.characteristic_triality
#print axioms Liu1912.Cartan.Based.PairGlue.characteristic_triality

#check Liu1912.Cartan.Based.Kostant.Poly
#print axioms Liu1912.Cartan.Based.Kostant.Poly

#check Liu1912.Cartan.Based.Kostant.pre
#print axioms Liu1912.Cartan.Based.Kostant.pre

#check Liu1912.Cartan.Based.Kostant.pre_linear
#print axioms Liu1912.Cartan.Based.Kostant.pre_linear

#check Liu1912.Cartan.Based.Kostant.pre_comp
#print axioms Liu1912.Cartan.Based.Kostant.pre_comp

#check Liu1912.Cartan.Based.Kostant.invariants
#print axioms Liu1912.Cartan.Based.Kostant.invariants

#check Liu1912.Cartan.Based.Kostant.stable
#print axioms Liu1912.Cartan.Based.Kostant.stable

#check Liu1912.Cartan.Based.Kostant.scale_stable
#print axioms Liu1912.Cartan.Based.Kostant.scale_stable

#check Liu1912.Cartan.Based.Kostant.project
#print axioms Liu1912.Cartan.Based.Kostant.project

#check Liu1912.Cartan.Based.Kostant.project_eval
#print axioms Liu1912.Cartan.Based.Kostant.project_eval

#check Liu1912.Cartan.Based.Kostant.restrict
#print axioms Liu1912.Cartan.Based.Kostant.restrict

#check Liu1912.Cartan.Based.Kostant.restrict_linear
#print axioms Liu1912.Cartan.Based.Kostant.restrict_linear

#check Liu1912.Cartan.Based.Kostant.restrict_action
#print axioms Liu1912.Cartan.Based.Kostant.restrict_action

#check Liu1912.Cartan.Based.Kostant.Chevalley
#print axioms Liu1912.Cartan.Based.Kostant.Chevalley

#check Liu1912.Cartan.Based.Kostant.Chevalley.extend
#print axioms Liu1912.Cartan.Based.Kostant.Chevalley.extend

#check Liu1912.Cartan.Based.Kostant.Chevalley.restrict_extend
#print axioms Liu1912.Cartan.Based.Kostant.Chevalley.restrict_extend

#check Liu1912.Cartan.Based.Kostant.Chevalley.invariant
#print axioms Liu1912.Cartan.Based.Kostant.Chevalley.invariant

#check Liu1912.Cartan.Based.Kostant.Chevalley.determine
#print axioms Liu1912.Cartan.Based.Kostant.Chevalley.determine

#check Liu1912.Cartan.Based.Kostant.Chevalley.diagram
#print axioms Liu1912.Cartan.Based.Kostant.Chevalley.diagram

#check Liu1912.Cartan.Based.Kostant.restrict_scale
#print axioms Liu1912.Cartan.Based.Kostant.restrict_scale

#check Liu1912.Cartan.Based.Kostant.Chevalley.homogeneous
#print axioms Liu1912.Cartan.Based.Kostant.Chevalley.homogeneous

#check Liu1912.Cartan.Based.Kostant.zero_of_scalars
#print axioms Liu1912.Cartan.Based.Kostant.zero_of_scalars

#check Liu1912.Cartan.Based.Kostant.interpolate
#print axioms Liu1912.Cartan.Based.Kostant.interpolate

#check Liu1912.Cartan.Based.Kostant.evaluate
#print axioms Liu1912.Cartan.Based.Kostant.evaluate

#check Liu1912.Cartan.Based.Kostant.Slice
#print axioms Liu1912.Cartan.Based.Kostant.Slice

#check Liu1912.Cartan.Based.Kostant.Tuple
#print axioms Liu1912.Cartan.Based.Kostant.Tuple

#check Liu1912.Cartan.Based.Kostant.Slice.atLie
#print axioms Liu1912.Cartan.Based.Kostant.Slice.atLie

#check Liu1912.Cartan.Based.Kostant.Slice.atLie_apply
#print axioms Liu1912.Cartan.Based.Kostant.Slice.atLie_apply

#check Liu1912.Cartan.Based.Kostant.Slice.liePoint
#print axioms Liu1912.Cartan.Based.Kostant.Slice.liePoint

#check Liu1912.Cartan.Based.Kostant.Slice.lie_linear
#print axioms Liu1912.Cartan.Based.Kostant.Slice.lie_linear

#check Liu1912.Cartan.Based.Kostant.Slice.image
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image

#check Liu1912.Cartan.Based.Kostant.Slice.natural
#print axioms Liu1912.Cartan.Based.Kostant.Slice.natural

#check Liu1912.Cartan.Based.Kostant.Slice.image_map
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image_map

#check Liu1912.Cartan.Based.Kostant.moved
#print axioms Liu1912.Cartan.Based.Kostant.moved

#check Liu1912.Cartan.Based.Kostant.Slice.moved_point
#print axioms Liu1912.Cartan.Based.Kostant.Slice.moved_point

#check Liu1912.Cartan.Based.Kostant.Slice.image_moved
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image_moved

#check Liu1912.Cartan.Based.Kostant.scaled
#print axioms Liu1912.Cartan.Based.Kostant.scaled

#check Liu1912.Cartan.Based.Kostant.Slice.scale_point
#print axioms Liu1912.Cartan.Based.Kostant.Slice.scale_point

#check Liu1912.Cartan.Based.Kostant.Slice.image_scalar
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image_scalar

#check Liu1912.Cartan.Based.Kostant.constant
#print axioms Liu1912.Cartan.Based.Kostant.constant

#check Liu1912.Cartan.Based.Kostant.specialize
#print axioms Liu1912.Cartan.Based.Kostant.specialize

#check Liu1912.Cartan.Based.Kostant.Slice.image_eval
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image_eval

#check Liu1912.Cartan.Based.Kostant.Slice.image_scaled
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image_scaled

#check Liu1912.Cartan.Based.Kostant.Slice.weighted
#print axioms Liu1912.Cartan.Based.Kostant.Slice.weighted

#check Liu1912.Cartan.Based.Kostant.Slice.equivariant
#print axioms Liu1912.Cartan.Based.Kostant.Slice.equivariant

#check Liu1912.Cartan.Based.Hit.Coeff
#print axioms Liu1912.Cartan.Based.Hit.Coeff

#check Liu1912.Cartan.Based.Hit.Component
#print axioms Liu1912.Cartan.Based.Hit.Component

#check Liu1912.Cartan.Based.Kostant.Slice.localImage
#print axioms Liu1912.Cartan.Based.Kostant.Slice.localImage

#check Liu1912.Cartan.Based.Kostant.Slice.toSection
#print axioms Liu1912.Cartan.Based.Kostant.Slice.toSection

#check Liu1912.Cartan.Based.Kostant.Slice.disc
#print axioms Liu1912.Cartan.Based.Kostant.Slice.disc

#check Liu1912.Cartan.Based.Kostant.Slice.disc_identity
#print axioms Liu1912.Cartan.Based.Kostant.Slice.disc_identity

#check Liu1912.Cartan.Based.Kostant.Slice.disc_on_cartan
#print axioms Liu1912.Cartan.Based.Kostant.Slice.disc_on_cartan

#check Liu1912.Cartan.Based.Kostant.etale_order
#print axioms Liu1912.Cartan.Based.Kostant.etale_order

#check Liu1912.Cartan.Based.Kostant.Slice.diamond
#print axioms Liu1912.Cartan.Based.Kostant.Slice.diamond

#check Liu1912.Cartan.Based.Kostant.Slice.simple
#print axioms Liu1912.Cartan.Based.Kostant.Slice.simple

#check Liu1912.Cartan.Based.Kostant.Slice.diamond_of_simple
#print axioms Liu1912.Cartan.Based.Kostant.Slice.diamond_of_simple

#check Liu1912.Cartan.Based.Hit.purePower
#print axioms Liu1912.Cartan.Based.Hit.purePower

#check Liu1912.Cartan.Based.Hit.purePower_smul
#print axioms Liu1912.Cartan.Based.Hit.purePower_smul

#check Liu1912.Cartan.Based.Hit.powerFrame
#print axioms Liu1912.Cartan.Based.Hit.powerFrame

#check Liu1912.Cartan.Based.Hit.powerFrame_one
#print axioms Liu1912.Cartan.Based.Hit.powerFrame_one

#check Liu1912.Cartan.Based.Hit.pullFrame
#print axioms Liu1912.Cartan.Based.Hit.pullFrame

#check Liu1912.Cartan.Based.Hit.pullFrame_apply
#print axioms Liu1912.Cartan.Based.Hit.pullFrame_apply

#check Liu1912.Cartan.Based.Hit.transition_iff
#print axioms Liu1912.Cartan.Based.Hit.transition_iff

#check Liu1912.Cartan.Based.Hit.test
#print axioms Liu1912.Cartan.Based.Hit.test

#check Liu1912.Cartan.Based.Hit.test_tmul
#print axioms Liu1912.Cartan.Based.Hit.test_tmul

#check Liu1912.Cartan.Based.Hit.test_map
#print axioms Liu1912.Cartan.Based.Hit.test_map

#check Liu1912.Cartan.Based.Hit.test_move
#print axioms Liu1912.Cartan.Based.Hit.test_move

#check Liu1912.Cartan.Based.Hit.equivariance_iff
#print axioms Liu1912.Cartan.Based.Hit.equivariance_iff

#check Liu1912.Cartan.Based.Hit.mapPower
#print axioms Liu1912.Cartan.Based.Hit.mapPower

#check Liu1912.Cartan.Based.Hit.mapPower_pure
#print axioms Liu1912.Cartan.Based.Hit.mapPower_pure

#check Liu1912.Cartan.Based.Hit.squareMap
#print axioms Liu1912.Cartan.Based.Hit.squareMap

#check Liu1912.Cartan.Based.Hit.tensorMap
#print axioms Liu1912.Cartan.Based.Hit.tensorMap

#check Liu1912.Cartan.Based.Hit.tensorMap_pure
#print axioms Liu1912.Cartan.Based.Hit.tensorMap_pure

#check Liu1912.Cartan.Based.Hit.Line
#print axioms Liu1912.Cartan.Based.Hit.Line

#check Liu1912.Cartan.Based.Hit.Form
#print axioms Liu1912.Cartan.Based.Hit.Form

#check Liu1912.Cartan.Based.Hit.restrictAlg
#print axioms Liu1912.Cartan.Based.Hit.restrictAlg

#check Liu1912.Cartan.Based.Hit.res_base
#print axioms Liu1912.Cartan.Based.Hit.res_base

#check Liu1912.Cartan.Based.Hit.restrictLine
#print axioms Liu1912.Cartan.Based.Hit.restrictLine

#check Liu1912.Cartan.Based.Hit.restrictForm
#print axioms Liu1912.Cartan.Based.Hit.restrictForm

#check Liu1912.Cartan.Based.Hit.writeLine
#print axioms Liu1912.Cartan.Based.Hit.writeLine

#check Liu1912.Cartan.Based.Hit.restrict_write
#print axioms Liu1912.Cartan.Based.Hit.restrict_write

#check Liu1912.Cartan.Based.Hit.baseFrame
#print axioms Liu1912.Cartan.Based.Hit.baseFrame

#check Liu1912.Cartan.Based.Hit.baseFrame_one
#print axioms Liu1912.Cartan.Based.Hit.baseFrame_one

#check Liu1912.Cartan.Based.Hit.lineFrame
#print axioms Liu1912.Cartan.Based.Hit.lineFrame

#check Liu1912.Cartan.Based.Hit.lineFrame_apply
#print axioms Liu1912.Cartan.Based.Hit.lineFrame_apply

#check Liu1912.Cartan.Based.Hit.write_bijective
#print axioms Liu1912.Cartan.Based.Hit.write_bijective

#check Liu1912.Cartan.Based.Hit.write_iff
#print axioms Liu1912.Cartan.Based.Hit.write_iff

#check Liu1912.Cartan.Based.Hit.coord
#print axioms Liu1912.Cartan.Based.Hit.coord

#check Liu1912.Cartan.Based.Hit.coord_spec
#print axioms Liu1912.Cartan.Based.Hit.coord_spec

#check Liu1912.Cartan.Based.Hit.restrict_coord
#print axioms Liu1912.Cartan.Based.Hit.restrict_coord

#check Liu1912.Cartan.Based.Hit.deckAlg
#print axioms Liu1912.Cartan.Based.Hit.deckAlg

#check Liu1912.Cartan.Based.Hit.deckLine
#print axioms Liu1912.Cartan.Based.Hit.deckLine

#check Liu1912.Cartan.Based.Hit.pull
#print axioms Liu1912.Cartan.Based.Hit.pull

#check Liu1912.Cartan.Based.Hit.act
#print axioms Liu1912.Cartan.Based.Hit.act

#check Liu1912.Cartan.Based.Hit.deck_write
#print axioms Liu1912.Cartan.Based.Hit.deck_write

#check Liu1912.Cartan.Based.Hit.ratio_on
#print axioms Liu1912.Cartan.Based.Hit.ratio_on

#check Liu1912.Cartan.Based.Hit.TensorSection
#print axioms Liu1912.Cartan.Based.Hit.TensorSection

#check Liu1912.Cartan.Based.Hit.pull_iff
#print axioms Liu1912.Cartan.Based.Hit.pull_iff

#check Liu1912.Cartan.Based.Hit.overlap_iff
#print axioms Liu1912.Cartan.Based.Hit.overlap_iff

#check Liu1912.Cartan.Based.Hit.TensorSection.component
#print axioms Liu1912.Cartan.Based.Hit.TensorSection.component

#check Liu1912.Cartan.Based.Hit.Component.tensor
#print axioms Liu1912.Cartan.Based.Hit.Component.tensor

#check Liu1912.Cartan.Based.Hit.componentEquiv
#print axioms Liu1912.Cartan.Based.Hit.componentEquiv

#check Liu1912.Cartan.Based.Hit.write_restrict
#print axioms Liu1912.Cartan.Based.Hit.write_restrict

#check Liu1912.Cartan.Based.Hit.Component.agree
#print axioms Liu1912.Cartan.Based.Hit.Component.agree

#check Liu1912.Cartan.Based.Hit.preimage_cover
#print axioms Liu1912.Cartan.Based.Hit.preimage_cover

#check Liu1912.Cartan.Based.Hit.aux_ext
#print axioms Liu1912.Cartan.Based.Hit.aux_ext

#check Liu1912.Cartan.Based.Hit.write_ext
#print axioms Liu1912.Cartan.Based.Hit.write_ext

#check Liu1912.Cartan.Based.Hit.Matches
#print axioms Liu1912.Cartan.Based.Hit.Matches

#check Liu1912.Cartan.Based.Hit.Component.on_frame
#print axioms Liu1912.Cartan.Based.Hit.Component.on_frame

#check Liu1912.Cartan.Based.Hit.pull_res
#print axioms Liu1912.Cartan.Based.Hit.pull_res

#check Liu1912.Cartan.Based.Hit.Compatible
#print axioms Liu1912.Cartan.Based.Hit.Compatible

#check Liu1912.Cartan.Based.Hit.Compatible.symm
#print axioms Liu1912.Cartan.Based.Hit.Compatible.symm

#check Liu1912.Cartan.Based.Hit.Component.scalar
#print axioms Liu1912.Cartan.Based.Hit.Component.scalar

#check Liu1912.Cartan.Based.Hit.Component.scalar_spec
#print axioms Liu1912.Cartan.Based.Hit.Component.scalar_spec

#check Liu1912.Cartan.Based.Hit.Component.scalar_value
#print axioms Liu1912.Cartan.Based.Hit.Component.scalar_value

#check Liu1912.Cartan.Based.Hit.Component.reCoeff
#print axioms Liu1912.Cartan.Based.Hit.Component.reCoeff

#check Liu1912.Cartan.Based.Hit.Component.reCoeff_equiv
#print axioms Liu1912.Cartan.Based.Hit.Component.reCoeff_equiv

#check Liu1912.Cartan.Based.Hit.matches_trans
#print axioms Liu1912.Cartan.Based.Hit.matches_trans

#check Liu1912.Cartan.Based.Hit.Component.reframe
#print axioms Liu1912.Cartan.Based.Hit.Component.reframe

#check Liu1912.Cartan.Based.Hit.Component.reframe_spec
#print axioms Liu1912.Cartan.Based.Hit.Component.reframe_spec

#check Liu1912.Cartan.Based.Hit.Compatible.refl
#print axioms Liu1912.Cartan.Based.Hit.Compatible.refl

#check Liu1912.Cartan.Based.Hit.Compatible.trans
#print axioms Liu1912.Cartan.Based.Hit.Compatible.trans

#check Liu1912.Cartan.Based.Hit.Compatible.unique
#print axioms Liu1912.Cartan.Based.Hit.Compatible.unique

#check Liu1912.Cartan.Based.Hit.Component.reframe_self
#print axioms Liu1912.Cartan.Based.Hit.Component.reframe_self

#check Liu1912.Cartan.Based.Hit.Component.reframe_trans
#print axioms Liu1912.Cartan.Based.Hit.Component.reframe_trans

#check Liu1912.Cartan.Based.Hit.atlasEquiv
#print axioms Liu1912.Cartan.Based.Hit.atlasEquiv

#check Liu1912.Cartan.Based.Hit.tensorAtlasEquiv
#print axioms Liu1912.Cartan.Based.Hit.tensorAtlasEquiv

#check Liu1912.Cartan.Based.Hit.tensorAtlasEquiv_spec
#print axioms Liu1912.Cartan.Based.Hit.tensorAtlasEquiv_spec

#check Liu1912.Cartan.Based.Hit.Checks.square_direction
#print axioms Liu1912.Cartan.Based.Hit.Checks.square_direction

#check Liu1912.Cartan.Based.Hit.Checks.rank_zero
#print axioms Liu1912.Cartan.Based.Hit.Checks.rank_zero

#check Liu1912.Cartan.Based.Hit.Checks.Plane
#print axioms Liu1912.Cartan.Based.Hit.Checks.Plane

#check Liu1912.Cartan.Based.Hit.Checks.Sheets
#print axioms Liu1912.Cartan.Based.Hit.Checks.Sheets

#check Liu1912.Cartan.Based.Hit.Checks.rotate
#print axioms Liu1912.Cartan.Based.Hit.Checks.rotate

#check Liu1912.Cartan.Based.Hit.Checks.cyclePull
#print axioms Liu1912.Cartan.Based.Hit.Checks.cyclePull

#check Liu1912.Cartan.Based.Hit.Checks.orbit
#print axioms Liu1912.Cartan.Based.Hit.Checks.orbit

#check Liu1912.Cartan.Based.Hit.Checks.rotate_three
#print axioms Liu1912.Cartan.Based.Hit.Checks.rotate_three

#check Liu1912.Cartan.Based.Hit.Checks.cyclic_direction
#print axioms Liu1912.Cartan.Based.Hit.Checks.cyclic_direction

#check Liu1912.Cartan.Based.Kostant.SliceRing
#print axioms Liu1912.Cartan.Based.Kostant.SliceRing

#check Liu1912.Cartan.Based.Kostant.genericTuple
#print axioms Liu1912.Cartan.Based.Kostant.genericTuple

#check Liu1912.Cartan.Based.Kostant.asPoint
#print axioms Liu1912.Cartan.Based.Kostant.asPoint

#check Liu1912.Cartan.Based.Kostant.asPoint_genericTuple
#print axioms Liu1912.Cartan.Based.Kostant.asPoint_genericTuple

#check Liu1912.Cartan.Based.Kostant.Slice.pullback
#print axioms Liu1912.Cartan.Based.Kostant.Slice.pullback

#check Liu1912.Cartan.Based.Kostant.Slice.IsKostant
#print axioms Liu1912.Cartan.Based.Kostant.Slice.IsKostant

#check Liu1912.Cartan.Based.Kostant.Slice.ringEquiv
#print axioms Liu1912.Cartan.Based.Kostant.Slice.ringEquiv

#check Liu1912.Cartan.Based.Kostant.Slice.points
#print axioms Liu1912.Cartan.Based.Kostant.Slice.points

#check Liu1912.Cartan.Based.Kostant.Slice.points_apply
#print axioms Liu1912.Cartan.Based.Kostant.Slice.points_apply

#check Liu1912.Cartan.Based.Kostant.Slice.image_bijective
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image_bijective

#check Liu1912.Cartan.Based.Kostant.Slice.decode
#print axioms Liu1912.Cartan.Based.Kostant.Slice.decode

#check Liu1912.Cartan.Based.Kostant.Slice.image_decode
#print axioms Liu1912.Cartan.Based.Kostant.Slice.image_decode

#check Liu1912.Cartan.Based.Kostant.Slice.decode_image
#print axioms Liu1912.Cartan.Based.Kostant.Slice.decode_image

#check Liu1912.Cartan.Based.Kostant.Slice.decode_equivariant
#print axioms Liu1912.Cartan.Based.Kostant.Slice.decode_equivariant

#check Liu1912.Cartan.Based.Kostant.Slice.decode_weighted
#print axioms Liu1912.Cartan.Based.Kostant.Slice.decode_weighted

#check Liu1912.Cartan.Based.Kostant.Slice.unpack
#print axioms Liu1912.Cartan.Based.Kostant.Slice.unpack

#check Liu1912.Cartan.Based.Kostant.Slice.fromSection
#print axioms Liu1912.Cartan.Based.Kostant.Slice.fromSection

#check Liu1912.Cartan.Based.Kostant.Slice.sectionEquiv
#print axioms Liu1912.Cartan.Based.Kostant.Slice.sectionEquiv

#check Liu1912.Cartan.Based.Kostant.Slice.characteristicOf
#print axioms Liu1912.Cartan.Based.Kostant.Slice.characteristicOf

#check Liu1912.Cartan.Based.Kostant.Slice.hitEquiv
#print axioms Liu1912.Cartan.Based.Kostant.Slice.hitEquiv

#check Liu1912.Cartan.Based.Kostant.Slice.hitEquiv_apply
#print axioms Liu1912.Cartan.Based.Kostant.Slice.hitEquiv_apply

#check Liu1912.Cartan.Based.Kostant.Slice.HitDiamond
#print axioms Liu1912.Cartan.Based.Kostant.Slice.HitDiamond

#check Liu1912.Cartan.Based.Kostant.Slice.hit_simple
#print axioms Liu1912.Cartan.Based.Kostant.Slice.hit_simple

#check Liu1912.Cartan.Based.Kostant.Slice.diamond_iff
#print axioms Liu1912.Cartan.Based.Kostant.Slice.diamond_iff

#check Liu1912.Cartan.Based.Kostant.Slice.disc_germ
#print axioms Liu1912.Cartan.Based.Kostant.Slice.disc_germ

#check Liu1912.Cartan.Based.Kostant.Slice.regular_iff
#print axioms Liu1912.Cartan.Based.Kostant.Slice.regular_iff

#check Liu1912.Cartan.Based.Kostant.Slice.hitchin_D4
#print axioms Liu1912.Cartan.Based.Kostant.Slice.hitchin_D4

#check Liu1912.Cartan.Based.Kostant.Slice.hitchin_E6
#print axioms Liu1912.Cartan.Based.Kostant.Slice.hitchin_E6

#check Liu1912.Cartan.Based.Kostant.Slice.hitchin_triality
#print axioms Liu1912.Cartan.Based.Kostant.Slice.hitchin_triality

#check Liu1912.Cartan.Based.Hit.framed_basis
#print axioms Liu1912.Cartan.Based.Hit.framed_basis

#check Liu1912.Cartan.Based.Hit.BasisSection
#print axioms Liu1912.Cartan.Based.Hit.BasisSection

#check Liu1912.Cartan.Based.Hit.BasisSection.ext
#print axioms Liu1912.Cartan.Based.Hit.BasisSection.ext

#check Liu1912.Cartan.Based.Hit.BasisSection.atlas
#print axioms Liu1912.Cartan.Based.Hit.BasisSection.atlas

#check Liu1912.Cartan.Based.Hit.restrict_self
#print axioms Liu1912.Cartan.Based.Hit.restrict_self

#check Liu1912.Cartan.Based.Hit.BasisSection.frame_independent
#print axioms Liu1912.Cartan.Based.Hit.BasisSection.frame_independent

#check Liu1912.Cartan.Based.Hit.BasisSection.on_frame
#print axioms Liu1912.Cartan.Based.Hit.BasisSection.on_frame

#check Liu1912.Cartan.Based.Hit.Component.onBasis
#print axioms Liu1912.Cartan.Based.Hit.Component.onBasis

#check Liu1912.Cartan.Based.Hit.BasisSection.recover
#print axioms Liu1912.Cartan.Based.Hit.BasisSection.recover

#check Liu1912.Cartan.Based.Hit.Component.recover
#print axioms Liu1912.Cartan.Based.Hit.Component.recover

#check Liu1912.Cartan.Based.Hit.basisEquiv
#print axioms Liu1912.Cartan.Based.Hit.basisEquiv

#check Liu1912.Cartan.Based.Hit.basisSectionZero
#print axioms Liu1912.Cartan.Based.Hit.basisSectionZero

#check Liu1912.Cartan.Based.Hit.BasisSection.zero_of_subsingleton
#print axioms Liu1912.Cartan.Based.Hit.BasisSection.zero_of_subsingleton

#check Liu1912.Cartan.Based.Hit.gradedEquiv
#print axioms Liu1912.Cartan.Based.Hit.gradedEquiv

#check Liu1912.Cartan.Based.Hit.graded_coeff
#print axioms Liu1912.Cartan.Based.Hit.graded_coeff

#check Liu1912.CurveScheme.FixedBase.RamifiedWeil
#print axioms Liu1912.CurveScheme.FixedBase.RamifiedWeil

#check Liu1912.CurveScheme.FixedBase.OrdinaryWeil
#print axioms Liu1912.CurveScheme.FixedBase.OrdinaryWeil

#check Liu1912.CurveScheme.FixedBase.distinct_signs
#print axioms Liu1912.CurveScheme.FixedBase.distinct_signs

#check Liu1912.CurveScheme.FixedBase.ForParameter
#print axioms Liu1912.CurveScheme.FixedBase.ForParameter

#check Liu1912.CurveScheme.FixedBase.specialize
#print axioms Liu1912.CurveScheme.FixedBase.specialize

#check Liu1912.CurveScheme.FixedBase.same_normalization
#print axioms Liu1912.CurveScheme.FixedBase.same_normalization

#check Liu1912.Cartan.SameRoot
#print axioms Liu1912.Cartan.SameRoot

#check Liu1912.Cartan.same_root
#print axioms Liu1912.Cartan.same_root

#check Liu1912.Cartan.OnModel
#print axioms Liu1912.Cartan.OnModel

#check Liu1912.Cartan.Chosen.on_model
#print axioms Liu1912.Cartan.Chosen.on_model

#check Liu1912.Cartan.DirectCover
#print axioms Liu1912.Cartan.DirectCover

#check Liu1912.Cartan.direct_of_chosen
#print axioms Liu1912.Cartan.direct_of_chosen

#check Liu1912.Cartan.Based.PairGlue.DirectSource
#print axioms Liu1912.Cartan.Based.PairGlue.DirectSource

#check Liu1912.Cartan.Based.PairGlue.GeometricSource.direct
#print axioms Liu1912.Cartan.Based.PairGlue.GeometricSource.direct

#check Liu1912.Cartan.Based.Principal.joint
#print axioms Liu1912.Cartan.Based.Principal.joint

#check Liu1912.Cartan.Based.Principal.joint_lie
#print axioms Liu1912.Cartan.Based.Principal.joint_lie

#check Liu1912.Cartan.Based.Principal.joint_closed
#print axioms Liu1912.Cartan.Based.Principal.joint_closed

#check Liu1912.Cartan.Based.Principal.joint_action
#print axioms Liu1912.Cartan.Based.Principal.joint_action

#check Liu1912.Cartan.Based.Principal.generated_action
#print axioms Liu1912.Cartan.Based.Principal.generated_action

#check Liu1912.Cartan.Based.Principal.principal
#print axioms Liu1912.Cartan.Based.Principal.principal

#check Liu1912.Cartan.Based.Principal.principal_simple
#print axioms Liu1912.Cartan.Based.Principal.principal_simple

#check Liu1912.Cartan.Based.Principal.grading
#print axioms Liu1912.Cartan.Based.Principal.grading

#check Liu1912.Cartan.Based.Principal.simple_grade
#print axioms Liu1912.Cartan.Based.Principal.simple_grade

#check Liu1912.Cartan.Based.Principal.simpleCoroots
#print axioms Liu1912.Cartan.Based.Principal.simpleCoroots

#check Liu1912.Cartan.Based.Principal.simpleCoroots_apply
#print axioms Liu1912.Cartan.Based.Principal.simpleCoroots_apply

#check Liu1912.Cartan.Based.Principal.cartan
#print axioms Liu1912.Cartan.Based.Principal.cartan

#check Liu1912.Cartan.Based.Principal.cartan_simple
#print axioms Liu1912.Cartan.Based.Principal.cartan_simple

#check Liu1912.Cartan.Based.Principal.cartan_injective
#print axioms Liu1912.Cartan.Based.Principal.cartan_injective

#check Liu1912.Cartan.Based.Principal.cartan_range
#print axioms Liu1912.Cartan.Based.Principal.cartan_range

#check Liu1912.Cartan.Based.Principal.lowering
#print axioms Liu1912.Cartan.Based.Principal.lowering

#check Liu1912.Cartan.Based.Principal.raiseMap
#print axioms Liu1912.Cartan.Based.Principal.raiseMap

#check Liu1912.Cartan.Based.Principal.raising
#print axioms Liu1912.Cartan.Based.Principal.raising

#check Liu1912.Cartan.Based.Principal.lower_one
#print axioms Liu1912.Cartan.Based.Principal.lower_one

#check Liu1912.Cartan.Based.Principal.lower_map
#print axioms Liu1912.Cartan.Based.Principal.lower_map

#check Liu1912.Cartan.Based.Principal.principal_bracket
#print axioms Liu1912.Cartan.Based.Principal.principal_bracket

#check Liu1912.Cartan.Based.Principal.raise_range
#print axioms Liu1912.Cartan.Based.Principal.raise_range

#check Liu1912.Cartan.Based.Principal.raising_unique
#print axioms Liu1912.Cartan.Based.Principal.raising_unique

#check Liu1912.Cartan.Based.Principal.simple_brackets
#print axioms Liu1912.Cartan.Based.Principal.simple_brackets

#check Liu1912.Cartan.Based.Principal.grade_scaling
#print axioms Liu1912.Cartan.Based.Principal.grade_scaling

#check Liu1912.Cartan.Based.Principal.grade_fixed
#print axioms Liu1912.Cartan.Based.Principal.grade_fixed

#check Liu1912.Cartan.Based.Principal.lower_fixed
#print axioms Liu1912.Cartan.Based.Principal.lower_fixed

#check Liu1912.Cartan.Based.Principal.cartan_move
#print axioms Liu1912.Cartan.Based.Principal.cartan_move

#check Liu1912.Cartan.Based.Principal.raising_fixed
#print axioms Liu1912.Cartan.Based.Principal.raising_fixed

#check Liu1912.Cartan.Based.Principal.part
#print axioms Liu1912.Cartan.Based.Principal.part

#check Liu1912.Cartan.Based.Principal.part_iff
#print axioms Liu1912.Cartan.Based.Principal.part_iff

#check Liu1912.Cartan.Based.Principal.Exponent
#print axioms Liu1912.Cartan.Based.Principal.Exponent

#check Liu1912.Cartan.Based.Principal.degree
#print axioms Liu1912.Cartan.Based.Principal.degree

#check Liu1912.Cartan.Based.Principal.degree_injective
#print axioms Liu1912.Cartan.Based.Principal.degree_injective

#check Liu1912.Cartan.Based.Principal.positive
#print axioms Liu1912.Cartan.Based.Principal.positive

#check Liu1912.Cartan.Based.Principal.pieces
#print axioms Liu1912.Cartan.Based.Principal.pieces

#check Liu1912.Cartan.Based.Principal.nonzero
#print axioms Liu1912.Cartan.Based.Principal.nonzero

#check Liu1912.Cartan.Based.Principal.eigen
#print axioms Liu1912.Cartan.Based.Principal.eigen

#check Liu1912.Cartan.Based.Principal.exponents
#print axioms Liu1912.Cartan.Based.Principal.exponents

#check Liu1912.Cartan.Based.Principal.direct
#print axioms Liu1912.Cartan.Based.Principal.direct

#check Liu1912.Cartan.Based.Principal.sum_injective
#print axioms Liu1912.Cartan.Based.Principal.sum_injective

#check Liu1912.Cartan.Based.Principal.Actions
#print axioms Liu1912.Cartan.Based.Principal.Actions

#check Liu1912.Cartan.Based.Principal.Actions.stable
#print axioms Liu1912.Cartan.Based.Principal.Actions.stable

#check Liu1912.Cartan.Based.Principal.Actions.onPiece
#print axioms Liu1912.Cartan.Based.Principal.Actions.onPiece

#check Liu1912.Cartan.Based.Principal.Actions.scaling
#print axioms Liu1912.Cartan.Based.Principal.Actions.scaling

#check Liu1912.Cartan.Based.Principal.Actions.slice
#print axioms Liu1912.Cartan.Based.Principal.Actions.slice

#check Liu1912.Cartan.Based.Principal.Actions.slice_formula
#print axioms Liu1912.Cartan.Based.Principal.Actions.slice_formula

#check Liu1912.Cartan.Based.Principal.higgs
#print axioms Liu1912.Cartan.Based.Principal.higgs

#check Liu1912.Cartan.Based.Principal.test_higgs
#print axioms Liu1912.Cartan.Based.Principal.test_higgs

#check Liu1912.Cartan.Based.Principal.Actions.tensor_image
#print axioms Liu1912.Cartan.Based.Principal.Actions.tensor_image

#check Liu1912.Cartan.Based.Principal.Actions.Hitchin
#print axioms Liu1912.Cartan.Based.Principal.Actions.Hitchin

#check Liu1912.Cartan.Based.Principal.Actions.inFrame
#print axioms Liu1912.Cartan.Based.Principal.Actions.inFrame

#check Liu1912.Cartan.Based.Principal.Actions.coordinates
#print axioms Liu1912.Cartan.Based.Principal.Actions.coordinates

#check Liu1912.Cartan.Based.Principal.Actions.coordinates_test
#print axioms Liu1912.Cartan.Based.Principal.Actions.coordinates_test

#check Liu1912.Cartan.Based.Principal.Actions.point
#print axioms Liu1912.Cartan.Based.Principal.Actions.point

#check Liu1912.Cartan.Based.Principal.Actions.point_image
#print axioms Liu1912.Cartan.Based.Principal.Actions.point_image

#check Liu1912.Cartan.Based.Principal.Actions.point_at
#print axioms Liu1912.Cartan.Based.Principal.Actions.point_at

#check Liu1912.Cartan.Based.Principal.Actions.equiv
#print axioms Liu1912.Cartan.Based.Principal.Actions.equiv

#check Liu1912.Cartan.Based.Principal.Actions.equiv_apply
#print axioms Liu1912.Cartan.Based.Principal.Actions.equiv_apply

#check Liu1912.Cartan.Based.Principal.Actions.transition
#print axioms Liu1912.Cartan.Based.Principal.Actions.transition

#check Liu1912.Cartan.Based.Principal.Actions.order
#print axioms Liu1912.Cartan.Based.Principal.Actions.order

#check Liu1912.Cartan.Based.Principal.Actions.Diamond
#print axioms Liu1912.Cartan.Based.Principal.Actions.Diamond

#check Liu1912.Cartan.Based.Principal.Actions.diamond_on
#print axioms Liu1912.Cartan.Based.Principal.Actions.diamond_on

#check Liu1912.Cartan.Based.Principal.Actions.simple
#print axioms Liu1912.Cartan.Based.Principal.Actions.simple

#check Liu1912.Cartan.Based.Principal.Actions.on_base
#print axioms Liu1912.Cartan.Based.Principal.Actions.on_base

#check Liu1912.Cartan.Based.Principal.Actions.base_order
#print axioms Liu1912.Cartan.Based.Principal.Actions.base_order

#check Liu1912.Cartan.Based.Principal.Actions.regular
#print axioms Liu1912.Cartan.Based.Principal.Actions.regular

#check Liu1912.Cartan.Based.Principal.Actions.source_D4
#print axioms Liu1912.Cartan.Based.Principal.Actions.source_D4

#check Liu1912.Cartan.Based.Principal.Actions.source_triality
#print axioms Liu1912.Cartan.Based.Principal.Actions.source_triality

#check Liu1912.Cartan.Based.Principal.Actions.source_E6
#print axioms Liu1912.Cartan.Based.Principal.Actions.source_E6

#check Liu1912.CurveScheme.base_rescale
#print axioms Liu1912.CurveScheme.base_rescale

#check Liu1912.CurveScheme.square_injective
#print axioms Liu1912.CurveScheme.square_injective

#check Liu1912.CurveScheme.ChangeUnit
#print axioms Liu1912.CurveScheme.ChangeUnit

#check Liu1912.CurveScheme.transport_square
#print axioms Liu1912.CurveScheme.transport_square

#check Liu1912.CurveScheme.ChangeUnit.self
#print axioms Liu1912.CurveScheme.ChangeUnit.self

#check Liu1912.CurveScheme.ChangeUnit.left
#print axioms Liu1912.CurveScheme.ChangeUnit.left

#check Liu1912.CurveScheme.ChangeUnit.right
#print axioms Liu1912.CurveScheme.ChangeUnit.right

#check Liu1912.CurveScheme.ChangeUnit.comp
#print axioms Liu1912.CurveScheme.ChangeUnit.comp

#check Liu1912.CurveScheme.ChangeUnit.unique
#print axioms Liu1912.CurveScheme.ChangeUnit.unique

#check Liu1912.CurveScheme.ChangeUnit.sign
#print axioms Liu1912.CurveScheme.ChangeUnit.sign

#check Liu1912.CurveScheme.ramified_from_chart
#print axioms Liu1912.CurveScheme.ramified_from_chart

#check Liu1912.CurveScheme.BranchChart.other
#print axioms Liu1912.CurveScheme.BranchChart.other

#check Liu1912.CurveScheme.BranchChart.choose_sign
#print axioms Liu1912.CurveScheme.BranchChart.choose_sign

#check Liu1912.CurveScheme.BranchChart.both_signs
#print axioms Liu1912.CurveScheme.BranchChart.both_signs

#check Liu1912.Cartan.Based.Hit.equivCoeff
#print axioms Liu1912.Cartan.Based.Hit.equivCoeff

#check Liu1912.Cartan.Based.Hit.evaluate
#print axioms Liu1912.Cartan.Based.Hit.evaluate

#check Liu1912.Cartan.Based.Hit.tests
#print axioms Liu1912.Cartan.Based.Hit.tests

#check Liu1912.Cartan.Based.Hit.tests_tmul
#print axioms Liu1912.Cartan.Based.Hit.tests_tmul

#check Liu1912.Cartan.Based.Hit.tests_add
#print axioms Liu1912.Cartan.Based.Hit.tests_add

#check Liu1912.Cartan.Based.Hit.frameTensor
#print axioms Liu1912.Cartan.Based.Hit.frameTensor

#check Liu1912.Cartan.Based.Hit.frameTensor_apply
#print axioms Liu1912.Cartan.Based.Hit.frameTensor_apply

#check Liu1912.Cartan.Based.Hit.associated
#print axioms Liu1912.Cartan.Based.Hit.associated

#check Liu1912.Cartan.Based.Hit.Power
#print axioms Liu1912.Cartan.Based.Hit.Power

#check Liu1912.Cartan.Based.Hit.Twist
#print axioms Liu1912.Cartan.Based.Hit.Twist

#check Liu1912.Cartan.Based.Hit.restrictAssociated
#print axioms Liu1912.Cartan.Based.Hit.restrictAssociated

#check Liu1912.Cartan.Based.Hit.restrictPower
#print axioms Liu1912.Cartan.Based.Hit.restrictPower

#check Liu1912.Cartan.Based.Hit.restrictTwist
#print axioms Liu1912.Cartan.Based.Hit.restrictTwist

#check Liu1912.Cartan.Based.Hit.compareTwist
#print axioms Liu1912.Cartan.Based.Hit.compareTwist

#check Liu1912.Cartan.Based.Hit.compareTwist_spec
#print axioms Liu1912.Cartan.Based.Hit.compareTwist_spec

#check Liu1912.Cartan.Based.Hit.tensorMap_tmul
#print axioms Liu1912.Cartan.Based.Hit.tensorMap_tmul

#check Liu1912.Cartan.Based.Hit.compareTwist_res
#print axioms Liu1912.Cartan.Based.Hit.compareTwist_res

#check Liu1912.Cartan.Based.Hit.frameTwist
#print axioms Liu1912.Cartan.Based.Hit.frameTwist

#check Liu1912.Cartan.Based.Hit.compareTwist_frame
#print axioms Liu1912.Cartan.Based.Hit.compareTwist_frame

#check Liu1912.Cartan.Based.Hit.compareTwist_injective
#print axioms Liu1912.Cartan.Based.Hit.compareTwist_injective

#check Liu1912.Cartan.Based.Hit.compareTwist_equiv
#print axioms Liu1912.Cartan.Based.Hit.compareTwist_equiv

#check Liu1912.Cartan.Based.Hit.compareTwist_onto
#print axioms Liu1912.Cartan.Based.Hit.compareTwist_onto

#check Liu1912.Cartan.Based.Hit.twistEquiv
#print axioms Liu1912.Cartan.Based.Hit.twistEquiv

#check Liu1912.Cartan.Based.Hit.associatedTensorEquiv
#print axioms Liu1912.Cartan.Based.Hit.associatedTensorEquiv

#check Liu1912.Cartan.Based.Hit.restrictAssociated_val
#print axioms Liu1912.Cartan.Based.Hit.restrictAssociated_val

#check Liu1912.Cartan.Based.Hit.restrictAssociated_self
#print axioms Liu1912.Cartan.Based.Hit.restrictAssociated_self

#check Liu1912.Cartan.Based.Hit.restrictAssociated_comp
#print axioms Liu1912.Cartan.Based.Hit.restrictAssociated_comp

#check Liu1912.Cartan.Based.Hit.associated_glue
#print axioms Liu1912.Cartan.Based.Hit.associated_glue

#check Liu1912.Cartan.Based.Hit.restrict_frameTwist
#print axioms Liu1912.Cartan.Based.Hit.restrict_frameTwist

#check Liu1912.Cartan.Based.Hit.restrictTwist_self
#print axioms Liu1912.Cartan.Based.Hit.restrictTwist_self

#check Liu1912.Cartan.Based.Hit.restrictTwist_comp
#print axioms Liu1912.Cartan.Based.Hit.restrictTwist_comp

#check Liu1912.Cartan.Based.Hit.twist_glue
#print axioms Liu1912.Cartan.Based.Hit.twist_glue

#check Liu1912.Cartan.Based.Hit.diagonal_iff
#print axioms Liu1912.Cartan.Based.Hit.diagonal_iff

#check Liu1912.Cartan.Based.Hit.associatedFixedEquiv
#print axioms Liu1912.Cartan.Based.Hit.associatedFixedEquiv

#check Liu1912.Cartan.Based.Hit.line_constant
#print axioms Liu1912.Cartan.Based.Hit.line_constant

#check Liu1912.Cartan.Based.Hit.tests_smul
#print axioms Liu1912.Cartan.Based.Hit.tests_smul

#check Liu1912.Cartan.Based.Hit.compareTwistLinear
#print axioms Liu1912.Cartan.Based.Hit.compareTwistLinear

#check Liu1912.Cartan.Based.Hit.equivariantForms
#print axioms Liu1912.Cartan.Based.Hit.equivariantForms

#check Liu1912.Cartan.Based.Hit.twistLinearEquiv
#print axioms Liu1912.Cartan.Based.Hit.twistLinearEquiv

#check Liu1912.Cartan.Based.Hit.TwistSection
#print axioms Liu1912.Cartan.Based.Hit.TwistSection

#check Liu1912.Cartan.Based.Hit.TwistSection.ext
#print axioms Liu1912.Cartan.Based.Hit.TwistSection.ext

#check Liu1912.Cartan.Based.Hit.TwistSection.frame_independent
#print axioms Liu1912.Cartan.Based.Hit.TwistSection.frame_independent

#check Liu1912.Cartan.Based.Hit.twistSectionZero
#print axioms Liu1912.Cartan.Based.Hit.twistSectionZero

#check Liu1912.Cartan.Based.Hit.TwistSection.tensor
#print axioms Liu1912.Cartan.Based.Hit.TwistSection.tensor

#check Liu1912.Cartan.Based.Hit.TwistSection.tensor_bijective
#print axioms Liu1912.Cartan.Based.Hit.TwistSection.tensor_bijective

#check Liu1912.Cartan.Based.Hit.twistBasisEquiv
#print axioms Liu1912.Cartan.Based.Hit.twistBasisEquiv

#check Liu1912.Cartan.Based.Hit.twistGradedEquiv
#print axioms Liu1912.Cartan.Based.Hit.twistGradedEquiv

#check Liu1912.Cartan.Based.Hit.twistGraded_apply
#print axioms Liu1912.Cartan.Based.Hit.twistGraded_apply

#check Liu1912.Cartan.Based.Hit.twistTensorEquiv
#print axioms Liu1912.Cartan.Based.Hit.twistTensorEquiv

#check Liu1912.Cartan.Based.Hit.twistTensor_apply
#print axioms Liu1912.Cartan.Based.Hit.twistTensor_apply

#check Liu1912.Cartan.Based.Kostant.Slice.twistedCharacteristic
#print axioms Liu1912.Cartan.Based.Kostant.Slice.twistedCharacteristic

#check Liu1912.Cartan.Based.Kostant.Slice.twistedHitEquiv
#print axioms Liu1912.Cartan.Based.Kostant.Slice.twistedHitEquiv

#check Liu1912.Cartan.Based.Kostant.Slice.twistedHitEquiv_apply
#print axioms Liu1912.Cartan.Based.Kostant.Slice.twistedHitEquiv_apply

#check Liu1912.Cartan.Based.Principal.Actions.AssociatedHitchin
#print axioms Liu1912.Cartan.Based.Principal.Actions.AssociatedHitchin

#check Liu1912.Cartan.Based.Principal.Actions.associatedHitchinEquiv
#print axioms Liu1912.Cartan.Based.Principal.Actions.associatedHitchinEquiv

#check Liu1912.Cartan.Based.Principal.Actions.associatedHitchin_apply
#print axioms Liu1912.Cartan.Based.Principal.Actions.associatedHitchin_apply

#check Liu1912.Cartan.Based.Principal.Actions.associated_coordinates
#print axioms Liu1912.Cartan.Based.Principal.Actions.associated_coordinates

#check Liu1912.Cartan.Based.Principal.Actions.associated_inFrame
#print axioms Liu1912.Cartan.Based.Principal.Actions.associated_inFrame

#check Liu1912.Cartan.Based.Kostant.Slice.zeroInclusions
#print axioms Liu1912.Cartan.Based.Kostant.Slice.zeroInclusions

#check Liu1912.Cartan.Based.Kostant.Slice.zeroInclusions_constant
#print axioms Liu1912.Cartan.Based.Kostant.Slice.zeroInclusions_constant

#check Liu1912.Cartan.Based.Kostant.Slice.zeroInclusions_notKostant
#print axioms Liu1912.Cartan.Based.Kostant.Slice.zeroInclusions_notKostant

#check Liu1912.Cartan.Based.Principal.canonical_matrix
#print axioms Liu1912.Cartan.Based.Principal.canonical_matrix

#check Liu1912.Cartan.Based.Principal.canonical_cartan
#print axioms Liu1912.Cartan.Based.Principal.canonical_cartan

#check Liu1912.Cartan.Based.Principal.identify
#print axioms Liu1912.Cartan.Based.Principal.identify

#check Liu1912.Cartan.Based.Principal.identify_simple
#print axioms Liu1912.Cartan.Based.Principal.identify_simple

#check Liu1912.Cartan.Based.Principal.identify_cartan
#print axioms Liu1912.Cartan.Based.Principal.identify_cartan

#check Liu1912.Cartan.Based.Principal.identify_root
#print axioms Liu1912.Cartan.Based.Principal.identify_root

#check Liu1912.Cartan.Based.Principal.raise_grade
#print axioms Liu1912.Cartan.Based.Principal.raise_grade

#check Liu1912.Cartan.Based.Principal.lower_grade
#print axioms Liu1912.Cartan.Based.Principal.lower_grade

#check Liu1912.Cartan.Based.Principal.principal_sl2
#print axioms Liu1912.Cartan.Based.Principal.principal_sl2

#check Liu1912.Cartan.Based.Principal.first_part_nonzero
#print axioms Liu1912.Cartan.Based.Principal.first_part_nonzero

#check Liu1912.Cartan.Based.Principal.extend_functionals
#print axioms Liu1912.Cartan.Based.Principal.extend_functionals

#check Liu1912.Cartan.Based.Principal.sum_duals_injective
#print axioms Liu1912.Cartan.Based.Principal.sum_duals_injective

#check Liu1912.Cartan.Based.Principal.Actions.liePoint_injective
#print axioms Liu1912.Cartan.Based.Principal.Actions.liePoint_injective

#check Liu1912.Cartan.Based.Principal.higgs_injective
#print axioms Liu1912.Cartan.Based.Principal.higgs_injective

#check Liu1912.CurveQuotient.same_germ
#print axioms Liu1912.CurveQuotient.same_germ

#check Liu1912.CurveGlobal.same_global_evaluation
#print axioms Liu1912.CurveGlobal.same_global_evaluation

#check Liu1912.CurveGlobal.change_parameter_point
#print axioms Liu1912.CurveGlobal.change_parameter_point

#check Liu1912.CurveGlobal.equivalent_point
#print axioms Liu1912.CurveGlobal.equivalent_point

#check Liu1912.Cartan.Based.Xmin.realize_ramified
#print axioms Liu1912.Cartan.Based.Xmin.realize_ramified

#check Liu1912.Cartan.Based.Xmin.realize_ordinary
#print axioms Liu1912.Cartan.Based.Xmin.realize_ordinary

#check Liu1912.CurveWeilBase.Model.ramified_specialization
#print axioms Liu1912.CurveWeilBase.Model.ramified_specialization

#check Liu1912.CurveScheme.SignedComparison
#print axioms Liu1912.CurveScheme.SignedComparison

#check Liu1912.CurveScheme.BranchChart.full
#print axioms Liu1912.CurveScheme.BranchChart.full

#check Liu1912.CurveScheme.FixedBase.ForParameter.every_square
#print axioms Liu1912.CurveScheme.FixedBase.ForParameter.every_square

#check Liu1912.Cartan.Based.Principal.principal_height
#print axioms Liu1912.Cartan.Based.Principal.principal_height

#check Liu1912.Cartan.Based.Principal.grading_height
#print axioms Liu1912.Cartan.Based.Principal.grading_height

#check Liu1912.Cartan.Based.Principal.eigenspace_eq_rootSpaces
#print axioms Liu1912.Cartan.Based.Principal.eigenspace_eq_rootSpaces

#check Liu1912.Cartan.Based.Principal.finrank_height
#print axioms Liu1912.Cartan.Based.Principal.finrank_height

#check Liu1912.Cartan.Based.Principal.finrank_positive_grade
#print axioms Liu1912.Cartan.Based.Principal.finrank_positive_grade

#check Liu1912.CurveScheme.chart_reflect
#print axioms Liu1912.CurveScheme.chart_reflect

#check Liu1912.CurveScheme.stalk_parameter_iff
#print axioms Liu1912.CurveScheme.stalk_parameter_iff

#check Liu1912.CurveScheme.stalk_index
#print axioms Liu1912.CurveScheme.stalk_index

#check Liu1912.CurveScheme.point_index
#print axioms Liu1912.CurveScheme.point_index

#check Liu1912.CurveScheme.identity_X
#print axioms Liu1912.CurveScheme.identity_X

#check Liu1912.CurveScheme.BranchChart.stalk
#print axioms Liu1912.CurveScheme.BranchChart.stalk

#check Liu1912.CurveScheme.OrdinaryChart.stalk
#print axioms Liu1912.CurveScheme.OrdinaryChart.stalk

#check Liu1912.CurveQuotient.Indices
#print axioms Liu1912.CurveQuotient.Indices

#check Liu1912.CurveQuotient.TwoMaps.indices
#print axioms Liu1912.CurveQuotient.TwoMaps.indices

#check Liu1912.CurveQuotient.Reflected.stalks
#print axioms Liu1912.CurveQuotient.Reflected.stalks

#check Liu1912.CurveQuotient.Ordinary.stalks
#print axioms Liu1912.CurveQuotient.Ordinary.stalks

#check Liu1912.CurveScheme.BranchChart.odd_stalk
#print axioms Liu1912.CurveScheme.BranchChart.odd_stalk

#check Liu1912.Cartan.AtBranch.stalk
#print axioms Liu1912.Cartan.AtBranch.stalk

#check Liu1912.CurveExamples.not_polynomial_square
#print axioms Liu1912.CurveExamples.not_polynomial_square

#check Liu1912.CurveExamples.not_rational_square
#print axioms Liu1912.CurveExamples.not_rational_square

#check Liu1912.CurveExamples.formal_square
#print axioms Liu1912.CurveExamples.formal_square

#check Liu1912.Cartan.Based.Principal.HeightTable
#print axioms Liu1912.Cartan.Based.Principal.HeightTable

#check Liu1912.Cartan.Based.Principal.HeightTable.Checked
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.Checked

#check Liu1912.Cartan.Based.Principal.HeightTable.count
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.count

#check Liu1912.Cartan.Based.Principal.HeightTable.rows_D4
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.rows_D4

#check Liu1912.Cartan.Based.Principal.HeightTable.checked_D4
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.checked_D4

#check Liu1912.Cartan.Based.Principal.HeightTable.rows_E6
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.rows_E6

#check Liu1912.Cartan.Based.Principal.HeightTable.checked_E6
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.checked_E6

#check Liu1912.Cartan.Based.Principal.HeightTable.Matches
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.Matches

#check Liu1912.Cartan.Based.Principal.HeightTable.height_reflect
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.height_reflect

#check Liu1912.Cartan.Based.Principal.HeightTable.simple_match
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.simple_match

#check Liu1912.Cartan.Based.Principal.HeightTable.reflect_match
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.reflect_match

#check Liu1912.Cartan.Based.Principal.HeightTable.realize
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.realize

#check Liu1912.Cartan.Based.Principal.HeightTable.unique_root
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.unique_root

#check Liu1912.Cartan.Based.Principal.HeightTable.cover
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.cover

#check Liu1912.Cartan.Based.Principal.HeightTable.card
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.card

#check Liu1912.Cartan.Based.Principal.HeightTable.distribution
#print axioms Liu1912.Cartan.Based.Principal.HeightTable.distribution

#check Liu1912.Cartan.Based.Principal.height_card_D4
#print axioms Liu1912.Cartan.Based.Principal.height_card_D4

#check Liu1912.Cartan.Based.Principal.height_card_E6
#print axioms Liu1912.Cartan.Based.Principal.height_card_E6

#check Liu1912.Cartan.Based.Principal.height_drop_D4
#print axioms Liu1912.Cartan.Based.Principal.height_drop_D4

#check Liu1912.Cartan.Based.Principal.height_drop_E6
#print axioms Liu1912.Cartan.Based.Principal.height_drop_E6

#check Liu1912.Cartan.Reads
#print axioms Liu1912.Cartan.Reads

#check Liu1912.Cartan.Reads.unique
#print axioms Liu1912.Cartan.Reads.unique

#check Liu1912.Cartan.Reads.move
#print axioms Liu1912.Cartan.Reads.move

#check Liu1912.Cartan.Reads.move_root
#print axioms Liu1912.Cartan.Reads.move_root

#check Liu1912.Cartan.Reads.rescale
#print axioms Liu1912.Cartan.Reads.rescale

#check Liu1912.Cartan.AtBranch.read_root
#print axioms Liu1912.Cartan.AtBranch.read_root

#check Liu1912.CurveScheme.etale_rigid
#print axioms Liu1912.CurveScheme.etale_rigid

#check Liu1912.CurveScheme.origin
#print axioms Liu1912.CurveScheme.origin

#check Liu1912.CurveScheme.origin_closed
#print axioms Liu1912.CurveScheme.origin_closed

#check Liu1912.CurveScheme.origin_over
#print axioms Liu1912.CurveScheme.origin_over

#check Liu1912.CurveScheme.etale_unique
#print axioms Liu1912.CurveScheme.etale_unique

#check Liu1912.CurveScheme.EtaleChoice
#print axioms Liu1912.CurveScheme.EtaleChoice

#check Liu1912.CurveScheme.EtaleChoice.over
#print axioms Liu1912.CurveScheme.EtaleChoice.over

#check Liu1912.CurveScheme.EtaleChoice.bijective
#print axioms Liu1912.CurveScheme.EtaleChoice.bijective

#check Liu1912.CurveScheme.EtaleChoice.unique
#print axioms Liu1912.CurveScheme.EtaleChoice.unique

#check Liu1912.CurveScheme.EtaleChoice.unique_lift
#print axioms Liu1912.CurveScheme.EtaleChoice.unique_lift

#check Liu1912.CurveScheme.etale_choice
#print axioms Liu1912.CurveScheme.etale_choice

#check Liu1912.CurveScheme.EtaleChoice.factor
#print axioms Liu1912.CurveScheme.EtaleChoice.factor

#check Liu1912.CurveScheme.EtaleChoice.ramified
#print axioms Liu1912.CurveScheme.EtaleChoice.ramified

#check Liu1912.CurveScheme.EtaleChoice.ordinary
#print axioms Liu1912.CurveScheme.EtaleChoice.ordinary

#check Liu1912.CurveScheme.compare_squares
#print axioms Liu1912.CurveScheme.compare_squares

#check Liu1912.CurveScheme.no_deck_independence
#print axioms Liu1912.CurveScheme.no_deck_independence

#check Liu1912.CurveGlobal.transport_ramified
#print axioms Liu1912.CurveGlobal.transport_ramified

#check Liu1912.CurveGlobal.transport_ordinary
#print axioms Liu1912.CurveGlobal.transport_ordinary

#check Liu1912.CurveGlobal.exact_prescribed_parameter
#print axioms Liu1912.CurveGlobal.exact_prescribed_parameter

#check Liu1912.CurveGlobal.exact_ordinary_parameter
#print axioms Liu1912.CurveGlobal.exact_ordinary_parameter

#check Liu1912.CurveGlobal.swap_without_generic
#print axioms Liu1912.CurveGlobal.swap_without_generic

#check Liu1912.CurveScheme.FixedBase.OrdinaryOver
#print axioms Liu1912.CurveScheme.FixedBase.OrdinaryOver

#check Liu1912.CurveScheme.FixedBase.RamifiedOver
#print axioms Liu1912.CurveScheme.FixedBase.RamifiedOver

#check Liu1912.CurveScheme.FixedBase.ForParameter.ordinary_over
#print axioms Liu1912.CurveScheme.FixedBase.ForParameter.ordinary_over

#check Liu1912.CurveScheme.FixedBase.ForParameter.ramified_over
#print axioms Liu1912.CurveScheme.FixedBase.ForParameter.ramified_over

#check Liu1912.CurveScheme.FixedBase.OnDiagram
#print axioms Liu1912.CurveScheme.FixedBase.OnDiagram

#check Liu1912.CurveScheme.FixedBase.ForParameter.with_diagram
#print axioms Liu1912.CurveScheme.FixedBase.ForParameter.with_diagram

#check Liu1912.CurveGlobal.weilUnit
#print axioms Liu1912.CurveGlobal.weilUnit

#check Liu1912.CurveGlobal.weilUnit_bijective
#print axioms Liu1912.CurveGlobal.weilUnit_bijective

#check Liu1912.CurveGlobal.weilUnit_ramified
#print axioms Liu1912.CurveGlobal.weilUnit_ramified

#check Liu1912.CurveGlobal.Prescribed
#print axioms Liu1912.CurveGlobal.Prescribed

#check Liu1912.CurveGlobal.prescribed_at
#print axioms Liu1912.CurveGlobal.prescribed_at

#check Liu1912.CurveScheme.FixedBase.RamifiedWeil.prescribed
#print axioms Liu1912.CurveScheme.FixedBase.RamifiedWeil.prescribed

#check Liu1912.CurveScheme.FixedBase.OrdinaryWeil.prescribed
#print axioms Liu1912.CurveScheme.FixedBase.OrdinaryWeil.prescribed

#check Liu1912.Cartan.Based.Principal.grade_up
#print axioms Liu1912.Cartan.Based.Principal.grade_up

#check Liu1912.Cartan.Based.Principal.grade_down
#print axioms Liu1912.Cartan.Based.Principal.grade_down

#check Liu1912.Cartan.Based.Principal.ef_zero
#print axioms Liu1912.Cartan.Based.Principal.ef_zero

#check Liu1912.Cartan.Based.Principal.grade
#print axioms Liu1912.Cartan.Based.Principal.grade

#check Liu1912.Cartan.Based.Principal.ef_surjective
#print axioms Liu1912.Cartan.Based.Principal.ef_surjective

#check Liu1912.Cartan.Based.Principal.grade_complement
#print axioms Liu1912.Cartan.Based.Principal.grade_complement

#check Liu1912.Cartan.Based.Principal.degree_iff
#print axioms Liu1912.Cartan.Based.Principal.degree_iff

#check Liu1912.Cartan.Based.Principal.part_complement
#print axioms Liu1912.Cartan.Based.Principal.part_complement

#check Liu1912.Cartan.Based.Principal.part_count
#print axioms Liu1912.Cartan.Based.Principal.part_count

#check Liu1912.Cartan.Based.Principal.multiplicity_D4
#print axioms Liu1912.Cartan.Based.Principal.multiplicity_D4

#check Liu1912.Cartan.Based.Principal.support_D4
#print axioms Liu1912.Cartan.Based.Principal.support_D4

#check Liu1912.Cartan.Based.Principal.multiplicity_E6
#print axioms Liu1912.Cartan.Based.Principal.multiplicity_E6

#check Liu1912.Cartan.Based.Principal.support_E6
#print axioms Liu1912.Cartan.Based.Principal.support_E6

#check Liu1912.Cartan.AtBranch.square_chart
#print axioms Liu1912.Cartan.AtBranch.square_chart

#check Liu1912.Cartan.AtBranch.compare_roots
#print axioms Liu1912.Cartan.AtBranch.compare_roots

#check Liu1912.Cartan.DirectCover.compare
#print axioms Liu1912.Cartan.DirectCover.compare

#check Liu1912.CurveScheme.all_square_of_parameters
#print axioms Liu1912.CurveScheme.all_square_of_parameters

#check Liu1912.CurveScheme.dvr_stalk
#print axioms Liu1912.CurveScheme.dvr_stalk

#check Liu1912.CurveScheme.RegularPart.nonsquare_parameter
#print axioms Liu1912.CurveScheme.RegularPart.nonsquare_parameter

#check Liu1912.Cartan.AtBranch.stalk_obstruction
#print axioms Liu1912.Cartan.AtBranch.stalk_obstruction

#check Liu1912.CurveScheme.deckSheet
#print axioms Liu1912.CurveScheme.deckSheet

#check Liu1912.CurveScheme.deckSheet_fst
#print axioms Liu1912.CurveScheme.deckSheet_fst

#check Liu1912.CurveScheme.deckSheet_snd
#print axioms Liu1912.CurveScheme.deckSheet_snd

#check Liu1912.CurveScheme.deckSheet_one
#print axioms Liu1912.CurveScheme.deckSheet_one

#check Liu1912.CurveScheme.deckSheet_mul
#print axioms Liu1912.CurveScheme.deckSheet_mul

#check Liu1912.CurveScheme.deckSheet_isIso
#print axioms Liu1912.CurveScheme.deckSheet_isIso

#check Liu1912.CurveScheme.EtaleChoice.split
#print axioms Liu1912.CurveScheme.EtaleChoice.split

#check Liu1912.CurveScheme.EtaleChoice.translate
#print axioms Liu1912.CurveScheme.EtaleChoice.translate

#check Liu1912.CurveScheme.EtaleChoice.factor_all
#print axioms Liu1912.CurveScheme.EtaleChoice.factor_all

#check Liu1912.CurveScheme.FixedBase.AllSheets
#print axioms Liu1912.CurveScheme.FixedBase.AllSheets

#check Liu1912.CurveScheme.FixedBase.OnDiagram.all_sheets
#print axioms Liu1912.CurveScheme.FixedBase.OnDiagram.all_sheets

#check Liu1912.Cartan.Reads.exists
#print axioms Liu1912.Cartan.Reads.exists

#check Liu1912.Cartan.Reads.germ
#print axioms Liu1912.Cartan.Reads.germ

#check Liu1912.Cartan.Reads.pulled
#print axioms Liu1912.Cartan.Reads.pulled

#check Liu1912.Cartan.Based.stalkConstants
#print axioms Liu1912.Cartan.Based.stalkConstants

#check Liu1912.Cartan.Based.Pair.read_scalar
#print axioms Liu1912.Cartan.Based.Pair.read_scalar

#check Liu1912.Cartan.Based.Pair.read_weyl
#print axioms Liu1912.Cartan.Based.Pair.read_weyl

#check Liu1912.Cartan.Based.Pair.stalk_vector
#print axioms Liu1912.Cartan.Based.Pair.stalk_vector

#check Liu1912.Cartan.Based.PairGlue.Deck.extend_pairs
#print axioms Liu1912.Cartan.Based.PairGlue.Deck.extend_pairs

#check Liu1912.Cartan.Based.PairGlue.Data.unique_specialization
#print axioms Liu1912.Cartan.Based.PairGlue.Data.unique_specialization

#check Liu1912.Cartan.Based.PairGlue.Centers.values
#print axioms Liu1912.Cartan.Based.PairGlue.Centers.values

#check Liu1912.Cartan.Based.Principal.negative_zero
#print axioms Liu1912.Cartan.Based.Principal.negative_zero

#check Liu1912.Cartan.Based.Principal.grade_zero_and_span
#print axioms Liu1912.Cartan.Based.Principal.grade_zero_and_span

#check Liu1912.Cartan.Based.Principal.part_zero
#print axioms Liu1912.Cartan.Based.Principal.part_zero

#check Liu1912.Cartan.Based.Principal.ker_raising
#print axioms Liu1912.Cartan.Based.Principal.ker_raising

#check Liu1912.Cartan.Based.Principal.sum_range
#print axioms Liu1912.Cartan.Based.Principal.sum_range

#check Liu1912.Cartan.Based.Principal.MatrixChecks.standard_D4
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.standard_D4

#check Liu1912.Cartan.Based.Principal.MatrixChecks.standard_E6
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.standard_E6

#check Liu1912.Cartan.Based.Principal.MatrixChecks.reindex
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.reindex

#check Liu1912.Cartan.Based.Principal.MatrixChecks.numBasis
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.numBasis

#check Liu1912.Cartan.Based.Principal.MatrixChecks.compatible
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.compatible

#check Liu1912.Cartan.Based.Principal.MatrixChecks.realize_D4
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.realize_D4

#check Liu1912.Cartan.Based.Principal.MatrixChecks.realize_E6
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.realize_E6

#check Liu1912.Cartan.Based.Principal.MatrixChecks.canonical_D4
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.canonical_D4

#check Liu1912.Cartan.Based.Principal.MatrixChecks.canonical_E6
#print axioms Liu1912.Cartan.Based.Principal.MatrixChecks.canonical_E6

#check Liu1912.Cartan.Based.PairGlue.OnEveryModel
#print axioms Liu1912.Cartan.Based.PairGlue.OnEveryModel

#check Liu1912.Cartan.Based.PairGlue.GeometricSource.on_every_model
#print axioms Liu1912.Cartan.Based.PairGlue.GeometricSource.on_every_model

#check Liu1912.Cartan.Based.Principal.Actions.Models
#print axioms Liu1912.Cartan.Based.Principal.Actions.Models

#check Liu1912.Cartan.Based.Principal.Actions.associated_D4
#print axioms Liu1912.Cartan.Based.Principal.Actions.associated_D4

#check Liu1912.Cartan.Based.Principal.Actions.associated_triality
#print axioms Liu1912.Cartan.Based.Principal.Actions.associated_triality

#check Liu1912.Cartan.Based.Principal.Actions.associated_E6
#print axioms Liu1912.Cartan.Based.Principal.Actions.associated_E6

#check Liu1912.Cartan.Based.Pair.formal_weyl
#print axioms Liu1912.Cartan.Based.Pair.formal_weyl

#check Liu1912.Cartan.Based.PairGlue.Centers.realization
#print axioms Liu1912.Cartan.Based.PairGlue.Centers.realization

#check Liu1912.CurveScheme.SourceComparison
#print axioms Liu1912.CurveScheme.SourceComparison

#check Liu1912.CurveScheme.RegularPart.phase_one
#print axioms Liu1912.CurveScheme.RegularPart.phase_one

#check Liu1912.CurveQuotient.Presentation.ordinary_row
#print axioms Liu1912.CurveQuotient.Presentation.ordinary_row

#check Liu1912.CurveQuotient.Presentation.fixed_row
#print axioms Liu1912.CurveQuotient.Presentation.fixed_row

#check Liu1912.CurveQuotient.Presentation.exchanged_row
#print axioms Liu1912.CurveQuotient.Presentation.exchanged_row

#check Liu1912.Cartan.Based.Xmin.phase_one
#print axioms Liu1912.Cartan.Based.Xmin.phase_one

open Lean in
set_option maxHeartbeats 12000000 in
run_cmd
  let env ← getEnv
  let mods : Array Name := #[`Solution, `Instances, `Divisors, `Ramification, `Laurent, `FixedField, `Frames, `Surjection, `Descent, `LocalPoints, `Unramified, `FibreQuotient, `GenericSheets, `DiscInvariants, `LocalFactors, `SheetOrders, `IntegralOrders, `ProductPlace, `Nonbranch, `SheetSplit, `WeilPoints, `WeilChart, `CanonicalSource, `AffineSource, `NonbranchAffine, `PuncturedProduct, `CompletionCRT, `CompletionTensor, `CompletedFibre, `InertiaLift, `CompletedOrder, `CompletedSource, `FormalMap, `CurveIndex, `CurveDisc, `FixedParameter, `CurvePullback, `CurveCoordinates, `CurveParameter, `CurveQuotient, `CurveQuotientIndex, `CurveBase, `CurveTowers, `CurveWeilBase, `CurveWeilUniversal, `CurveWeil, `CurveFormal, `CurveModel, `CurveSource, `CurveComparison, `CurveScheme, `CurveSchemeCover, `CurveSchemeStalk, `CurveSchemeFibre, `CurveSchemeParameter, `CurveSchemeAction, `CurveSchemeSmooth, `CurveGeneric, `CurveGenericFibre, `CurveGenericScheme, `CurveSchemeDegree, `CurveSchemeMap, `CurveSchemeChart, `CurveCover, `CurveSchemeComparison, `CurveSmoothLocal, `CurveConnected, `CurveProjective, `CurveOpenModel, `CurveExtendSections, `CurveExtendMap, `CurveExtend, `CurveExtendOpen, `CurveRegularModel, `CurveTestFunction, `CurveTransport, `CurveSpec, `CurveSpecStalk, `CurveSpecFormal, `CurveSpecOpen, `CurveSpecChart, `CurveSpecCover, `CurveStalkTransport, `CurveInvariantAway, `CurveTensor, `CurveTensorScheme, `CurveTensorChart, `CurveTensorModel, `CurveQuotientDiagram, `CurveQuotientGlue, `CurveQuotientLabel, `CurveQuotientFinite, `CurveFibrePoints, `CurveQuotientPoints, `CurveQuotientDescAffine, `CurveQuotientDescChart, `CurveQuotientDesc, `CurveQuotientFormal, `CurveQuotientMove, `CurveProjection, `CurveQuotientStalk, `CurveQuotientChart, `CurveQuotientLocal, `CurveQuotientTest, `CurveWeights, `CurveCounts, `CurveGeometric, `CurveSupport, `CurveDivisors, `CurveCoequalizer, `CurveSanity, `CurveTube, `CurveGlobalField, `CurveGlobalSplit, `CurveGlobal, `CurveMeromorphic, `CurveOrders, `CurveRead, `CurveValues, `CurveValuation, `CurveRealization, `CurvePresent, `CurvePuncture, `CurveInvert, `CurveExamples, `CurveChecks, `CurveCanonical, `CurveIdentify, `CurveDenseModel, `CurveLaurentMap, `CurveTensorGerm, `CurveChange, `CurveMeromorphicMove, `CurveUnits, `CurveResult, `CurveDenseDimension, `CurveExtendProper, `CurveModelProjection, `CurveModelOpen, `CurveBoundary, `CurveCompatibility, `CurveMissingPoint, `CurveFromOpen, `CurveGenericPoint, `CurveOpenPoint, `CurvePointsOver, `CurveReflection, `CurveIntegralLift, `CurveMonodromy, `CurveRecover, `CurvePointChart, `CurveExpansionRigid, `CurveSchemePoint, `CurveFieldPoint, `CurveGenericArrow, `CurvePointReturn, `CurveGaloisPoint, `CurveQuadraticExtension, `CurveGaloisLabels, `CurveCameralDescent, `CurveDiagram, `CurveGenerators, `CurveWeyl, `CurveConjugation, `CurveLocalReflection, `CurveBranchInput, `CurveAtPoint, `CurveFromRegular, `CurveOneGeneric, `CurveTameParameter, `CurveDiscDeck, `CurveRotation, `CurveRootCycle, `CurveRootSigns, `CurveRootWall, `CurveRootAverage, `CurveCartan, `CurveDiscriminant, `CurveRootPair, `CurveCartanOpen, `CurveRootLattice, `CurveRootGroup, `CurveRootWord, `CurveRootChamber, `CurveRootFree, `CurveComponent, `CurveComponentConnect, `CurveComponentModel, `CurveProperUnit, `CurveRootVanish, `CurveGenericSection, `CurveCartanFrame, `CurveCartanRead, `CurveComponentRoot, `CurveAtlas, `CurveAtlasZero, `CurveAuxiliary, `CurveAtlasRoot, `CurveAtlasConnected, `CurveOddUnit, `CurveRootParameter, `CurveAtlasParameter, `CurveAtlasSource, `CurveWeylImage, `CurveDiagramGroup, `CurveCartanAlgebra, `CurveCartanDisc, `CurveDiagramPull, `CurveDiagramDescend, `CurveCartanTensor, `CurveJoint, `CurveCartanSection, `CurveTwistedFrame, `CurveTwistedAtlas, `CurvePairs, `CurveRootConjugate, `CurveChosenPoint, `CurveTwistedMove, `CurveCanonicalForms, `CurveSquareOver, `CurveChosenSource, `CurveFreeAction, `CurveInvariantChange, `CurveFreeRegular, `CurvePairAlgebra, `CurvePairSpace, `CurveMinTable, `CurveMinGraph, `CurveMinRoots, `CurveMinCover, `CurveMinCriterion, `CurveMinAction, `CurveMinPinned, `CurveMinTwist, `CurveDiagramEdges, `CurveRegularAffine, `CurveWeylFibre, `CurveFullFibre, `CurveRegularPairs, `CurveZeroPower, `CurveDifferentials, `CurveCanonicalPower, `CurveFrameRestriction, `CurveLocalFrame, `CurveFrameAtlas, `CurveHomogeneous, `CurveTorsorGraph, `CurveAtlasEquiv, `CurveConstruction, `CurveCases, `CurveMinIntegral, `CurveMinNatural, `CurveMinLift, `CurveMinRelation, `CurveMinActual, `CurveRelabel, `CurveIntegralQuotient, `CurveWeilField, `CurveWeilEvaluation, `CurveWeilNegative, `CurveWeilSource, `CurveIntegralRead, `CurveExact, `CurveIntegralExact, `CurveWeilAt, `CurveMinSpan, `CurveWeilOrdinary, `CurveControlExamples, `CurveNormalSections, `CurveNormalChart, `CurveNormalModel, `CurveNormalOpen, `CurveNormalSmooth, `CurveCompactify, `CurveNormalConnected, `CurveQuotientSmooth, `CurveQuotientProper, `CurvePairFinite, `CurvePairModel, `CurveOpenConstruction, `CurveInvariantGrade, `CurveDilation, `CurveWeightedChange, `CurvePairTransition, `CurvePairSymmetry, `CurvePairGlue, `CurvePairGlobal, `CurvePairAction, `CurvePairCoords, `CurvePairRestriction, `CurvePairInterface, `CurvePairLinear, `CurvePairProducts, `CurvePairForms, `CurvePairFamilies, `CurveFrameRatio, `CurveHitSection, `CurveHitAction, `CurveHitCocycle, `CurveHitDisc, `CurveHitRegular, `CurveHitCenters, `CurveHitSource, `CurveHitCases, `CurveAdjoint, `CurveChevalley, `CurveInterpolation, `CurveSlice, `CurveSliceAction, `CurveSliceWeight, `CurveHitComponent, `CurveSliceSection, `CurveSliceDisc, `CurveHitTensor, `CurveHitTensorMap, `CurveHitDifferential, `CurveHitComponentEquiv, `CurveHitGlue, `CurveHitAtlasEquiv, `CurveHitTensorChecks, `CurveKostant, `CurveKostantInverse, `CurveKostantGlue, `CurveHitchin, `CurveHitchinCases, `CurveHitBasis, `CurveHitGraded, `CurveWeilAtPoint, `CurveAllParameters, `CurveSameModel, `CurveSameRoot, `CurveMarkedModel, `CurveDirectCover, `CurveDirectSource, `CurveLieGrade, `CurvePinning, `CurvePrincipalAction, `CurvePrincipalDiagram, `CurvePrincipalSpace, `CurvePrincipalPieces, `CurvePrincipalSlice, `CurvePrincipalPoint, `CurvePrincipalFrame, `CurvePrincipalDiamond, `CurvePrincipalCases, `CurveSquareChange, `CurveWithChart, `CurveBothSigns, `CurveHitAssociated, `CurveHitTwist, `CurveHitTwistEquiv, `CurveHitAssociatedGlue, `CurveHitTwistGlue, `CurveHitTwistLinear, `CurveHitAssociatedBasis, `CurveHitAssociatedGraded, `CurvePrincipalAssociated, `CurveHitReverseCheck, `CurveLieIdentification, `CurvePrincipalTriple, `CurveLieTensor, `CurveWeilChange, `CurveIntegralOrders, `CurveWeilSpecialization, `CurveAnySign, `CurveRootHeight, `CurveStalkIndex, `CurveStalkLabels, `CurveStalkRoot, `CurveStalkBranch, `CurveStalkObstruction, `CurveHeightTable, `CurveRootTransport, `CurveEtaleUnique, `CurveEtaleChoice, `CurveEtaleFactor, `CurveSignDependence, `CurveWeilMove, `CurveWeilParameter, `CurveProjectionSwap, `CurveOverChoice, `CurveCompatibleCover, `CurvePrescribed, `CurvePrescribedMap, `CurvePrincipalEF, `CurvePrincipalComplement, `CurvePrincipalMultiplicity, `CurveRootComparison, `CurveRootDirect, `CurveStalkNonSquare, `CurveEtaleSplit, `CurveEtaleTranslate, `CurveAllSheets, `CurveReadGerm, `CurvePairGerm, `CurvePairExtension, `CurvePairValues, `CurvePrincipalKernel, `CurveGeckBasis, `CurveAllModels, `CurvePrincipalModels, `CurveFormalValues, `CurvePairRealization, `PhaseOne, `PhaseOneWeights]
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

