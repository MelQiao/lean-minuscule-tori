module

public import CurveSchemeCover
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.LocalRing

/-! Smoothness of the normal curves in Construction 19.3(1) and Lemma 19.4(3).
At a closed point of positive height, a uniformizer defines a flat map to
the affine line, unramified at the point. The residue extension is separable
over a perfect field. A maximal ideal of height zero is handled separately. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open IsLocalRing Polynomial

variable {A : Type} [CommRing A] [IsDedekindDomain A]

/-- Clearing the denominator of a local uniformizer preserves its principal ideal. -/
theorem exists_affine_uniformizer (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ t : A, t ≠ 0 ∧ t ∈ q ∧
      Ideal.span {algebraMap A (Localization.AtPrime q) t} =
        maximalIdeal (Localization.AtPrime q) := by
  let B := Localization.AtPrime q
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq _
  obtain ⟨⟨t, s⟩, he⟩ := IsLocalization.surj q.primeCompl
    (Submodule.IsPrincipal.generator (maximalIdeal B))
  have hs : Ideal.span {algebraMap A B t} = maximalIdeal B := by
    change _ * algebraMap A B (s : A) = algebraMap A B t at he
    rw [← he, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units B s),
      Ideal.span_singleton_generator]
  refine ⟨t, ?_, ?_, hs⟩
  · intro e
    rw [e, map_zero, Ideal.span_singleton_eq_bot.mpr rfl] at hs
    exact IsDiscreteValuationRing.not_a_field B hs.symm
  · rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff B q, ← hs]
    exact Ideal.subset_span (Set.mem_singleton _)

variable (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

theorem smoothAt_closed_of_dedekind (q : Ideal A) [hq : q.IsMaximal] :
    Algebra.IsSmoothAt K q := by
  by_cases hq0 : q = ⊥
  · let _ : Field A := (Ring.isField_iff_maximal_bot.mpr (hq0 ▸ hq)).toField
    exact Algebra.FormallySmooth.comp K A (Localization.AtPrime q)
  obtain ⟨t, ht0, ht, hs⟩ := exists_affine_uniformizer q hq0
  let f : K[X] →ₐ[K] A := aeval t
  let _ := f.toRingHom.toAlgebra
  have hX : algebraMap K[X] A X = t := aeval_X t
  have : IsScalarTower K K[X] A := .of_algebraMap_eq fun r => (f.commutes r).symm
  have : Algebra.FiniteType K[X] A := .of_restrictScalars_finiteType K K[X] A
  have : Algebra.FinitePresentation K[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.IsTorsionFree K[X] A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (transcendental_iff_injective.mp (Transcendental.of_mem_ne_top (K := K)
        hq.isPrime.ne_top ht0 ht))
  let p := q.under K[X]
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have : Algebra.IsUnramifiedAt K[X] q := by
    rw [Algebra.isUnramifiedAt_iff_map_eq K[X] p q]
    constructor
    · have : Algebra.FiniteType K q.ResidueField :=
        Algebra.FiniteType.trans (S := A) inferInstance inferInstance
      have := finite_of_finite_type_of_isJacobsonRing K q.ResidueField
      exact Algebra.isSeparable_tower_top_of_isSeparable K p.ResidueField q.ResidueField
    · rw [IsScalarTower.algebraMap_eq K[X] A (Localization.AtPrime q), ← Ideal.map_map]
      apply le_antisymm
      · rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.map_mono Ideal.map_comap_le
      · rw [← hs, Ideal.span_singleton_le_iff_mem]
        apply Ideal.mem_map_of_mem
        rw [← hX]
        apply Ideal.mem_map_of_mem
        rwa [Ideal.mem_under, hX]
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := K[X]) q
  exact Algebra.FormallySmooth.comp K K[X] (Localization.AtPrime q)

/-- The smooth locus is open and contains every maximal ideal. -/
theorem smooth_of_dedekind : Algebra.Smooth K A := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun x => ?_), ‹_›⟩
  obtain ⟨q, hq, hx⟩ := x.asIdeal.exists_le_maximal x.isPrime.ne_top
  exact ((PrimeSpectrum.le_iff_specializes x ⟨q, hq.isPrime⟩).mp hx).mem_open
    Algebra.isOpen_smoothLocus (smoothAt_closed_of_dedekind K q)

open AlgebraicGeometry CategoryTheory

/-- Stalkwise normality suffices on an integral complex curve of locally finite type. -/
theorem normal_smooth {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (hdim : topologicalKrullDim X ≤ 1)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) : Smooth π := by
  apply (HasRingHomProperty.iff_exists_appLE (P := @Smooth)
    (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).left).mpr
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨⟨⊤, isAffineOpen_top _⟩, ⟨U, hU⟩, hx, by simp, ?_⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := dedekind_sections hU hdim hn
  let _ := (constants π U).toAlgebra
  have := finiteType_sections π hU
  apply (RingHom.Smooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of ℂ)).inv _).mp
  exact smooth_of_dedekind (A := Γ(X, U)) ℂ

end Liu1912.CurveScheme
