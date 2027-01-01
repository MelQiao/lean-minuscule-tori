module

public import CurveOrders
public import CurveTube
public import Mathlib.RingTheory.Localization.Pi
public import Mathlib.Algebra.Regular.Pi

/-! The product of meromorphic germs is the total quotient ring, and for
a finite fibre it suffices to invert one function of positive order at
every point. This second assertion needs a single simultaneous bound. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Quadratic
open scoped nonZeroDivisors

variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X}

theorem total (l : Z ⟶ X) (x : X) :
    letI := (regular l x).toAlgebra
    IsFractionRing (Functions l x) (Meromorphic l x) := by
  have hh : (Functions l x)⁰ =
      Submonoid.pi Set.univ (fun z : Points l x => (completedAt z.val)⁰) := by
    ext a
    rw [← isRegular_iff_mem_nonZeroDivisors, Pi.isRegular_iff]
    change _ ↔ ∀ z : Points l x, z ∈ Set.univ → a z ∈ (completedAt z.val)⁰
    simp [isRegular_iff_mem_nonZeroDivisors]
  unfold IsFractionRing
  have hA : (regular l x).toAlgebra =
      (inferInstance : Algebra (Functions l x) (Meromorphic l x)) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [hh, hA]
  exact (inferInstance : IsLocalization (Submonoid.pi Set.univ (fun z : Points l x =>
    (completedAt z.val)⁰)) (∀ z : Points l x, FractionRing (completedAt z.val)))

theorem along_fibre {D : Type} [CommRing D] (J : Ideal D)
    (F : AdicCompletion J D ≃+* Functions l x) :
    letI := ((regular l x).comp F.toRingHom).toAlgebra
    IsFractionRing (AdicCompletion J D) (Meromorphic l x) := by
  let _ := (regular l x).toAlgebra
  exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
    (Meromorphic l x) F.symm).mp (total l x)

variable [Finite (Points l x)] (d : ∀ z : Points l x, completedAt z.val ≃+* O)

theorem puncture (t : Functions l x) (ht : ∀ z, 0 < (d z (t z) : L).order) :
    letI := (regular l x).toAlgebra
    IsLocalization.Away t (Meromorphic l x) := by
  let _ := (regular l x).toAlgebra
  have hn (z : Points l x) : (d z (t z) : L) ≠ 0 := by
    intro e
    have h := ht z
    rw [e, HahnSeries.order_zero] at h
    exact lt_irrefl _ h
  refine IsLocalization.Away.mk t ((regular_unit_iff d t).mpr ?_) ?_ ?_
  · intro z h
    apply hn z
    rw [h, map_zero, map_zero]
  · intro a
    let k (z : Points l x) := (-(series z (d z) a).order).toNat
    obtain ⟨N, hN⟩ := (Set.finite_range k).bddAbove
    have h (z : Points l x) : ∃ b : O,
        (b : L) = series z (d z) a * (d z (t z) : L) ^ N := by
      apply (coe_iff_order_nonneg _).mpr
      by_cases hz : series z (d z) a = 0
      · rw [hz, zero_mul, HahnSeries.order_zero]
      rw [HahnSeries.order_mul hz (pow_ne_zero _ (hn z)), HahnSeries.order_pow, nsmul_eq_mul]
      have h1 : k z ≤ N := hN (Set.mem_range_self z)
      have h2 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (d z (t z) : L).order from ht z)
        (Int.natCast_nonneg N)
      simp only [k] at h1
      omega
    choose b hb using h
    refine ⟨N, fun z => (d z).symm (b z), (allSeries d).injective ?_⟩
    funext z
    change allSeries d (a * regular l x t ^ N) z =
      allSeries d (regular l x (fun i => (d i).symm (b i))) z
    rw [allSeries_apply, allSeries_apply, map_mul, map_pow, series_regular, series_regular,
      RingEquiv.apply_symm_apply, hb]
  · intro a b h
    refine ⟨0, congrArg ((t ^ 0) * ·) ?_⟩
    funext z
    exact IsFractionRing.injective (completedAt z.val)
      (FractionRing (completedAt z.val)) (congrFun h z)

end Liu1912.CurveFibre
