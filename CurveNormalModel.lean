module

public import CurveNormalChart
public import CurveExtendSections
public import Mathlib.AlgebraicGeometry.Normalization

/-! Finite normal model of a normal integral scheme with a
generically finite dominant map to a smooth complex curve. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (hdim : topologicalKrullDim X ≤ 1)
    (q : Y ⟶ X) (hq : q (genericPoint Y) = genericPoint X)
    (fin : (pointPull q hq).Finite)
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))

variable [QuasiCompact q] [QuasiSeparated q]

include π hdim fin hn in
theorem normalization_finite : AlgebraicGeometry.IsFinite q.fromNormalization := by
  constructor
  intro S hS
  by_cases h : Nonempty S
  · let _ := (q.app S).hom.toAlgebra
    rw [q.fromNormalization_app hS, CommRingCat.hom_comp]
    exact (RingHom.Finite.of_surjective _
      (q.normalizationObjIso hS).symm.commRingCatIsoToRingEquiv.surjective).comp
      (show (algebraMap Γ(X, S) (integralClosure Γ(X, S) Γ(Y, q ⁻¹ᵁ S))).Finite from
        (normalization_chart π hdim q hq fin hn hS).1)
  · have := Extend.empty_sections q.fromNormalization h
    exact RingHom.Finite.of_surjective _ (fun a => ⟨0, Subsingleton.elim _ a⟩)

include π hdim fin hn in
theorem normalization_normal (y : q.normalization) :
    IsIntegrallyClosed (q.normalization.presheaf.stalk y) := by
  obtain ⟨S, hS, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := q.fromNormalization y) (U := ⊤) (by simp)
  have : Nonempty S := ⟨⟨_, hy⟩⟩
  let _ := (q.app S).hom.toAlgebra
  have := (normalization_chart π hdim q hq fin hn hS).2
  have h := hS.preimage q.fromNormalization
  have : IsIntegrallyClosed Γ(q.normalization, q.fromNormalization ⁻¹ᵁ S) :=
    IsIntegrallyClosed.of_equiv (q.normalizationObjIso hS).symm.commRingCatIsoToRingEquiv
  let z : q.fromNormalization ⁻¹ᵁ S := ⟨y, hy⟩
  let _ := TopCat.Presheaf.algebra_section_stalk q.normalization.presheaf z
  have : Nonempty (q.fromNormalization ⁻¹ᵁ S) := ⟨z⟩
  have := h.isLocalization_stalk z
  exact isIntegrallyClosed_of_isLocalization _ _
    (h.primeIdealOf z).asIdeal.primeCompl_le_nonZeroDivisors

end Liu1912.CurveScheme
