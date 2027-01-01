module

public import IntegralOrders
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! On a finite product of fields, an embedding of a single factor is
determined by a projection to a field. Recover the factor by its centre. -/

@[expose] public section
noncomputable section
namespace Liu1912.LocalFactors
open Quadratic

theorem factorField {K L : Type} [Field K] [Field L] [Algebra K L]
    {Y : Type} {F : Y → Type} [∀ y, Field (F y)] [∀ y, Algebra K (F y)]
    [Finite Y] (π : (∀ y, F y) →ₐ[K] L) :
    ∃ (y : Y) (i : F y →ₐ[K] L), i.comp (Pi.evalAlgHom K F y) = π := by
  classical
  obtain ⟨y, q, eq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq (R := F)
    ⟨RingHom.ker π, RingHom.ker_isPrime π⟩
  have he (a d : ∀ y, F y) (h : a y = d y) : π a = π d := by
    rw [← sub_eq_zero, ← map_sub]
    change a - d ∈ RingHom.ker π
    rw [← show (q.asIdeal.comap (Pi.evalRingHom F y)) = RingHom.ker π from
      congrArg PrimeSpectrum.asIdeal eq]
    change a y - d y ∈ q.asIdeal
    rw [h, sub_self]
    exact q.asIdeal.zero_mem
  obtain ⟨g, hg⟩ := (Function.surjective_eval y (β := F)).hasRightInverse
  have H (x) : g x y = x := hg x
  let i : F y →ₐ[K] L :=
    { toFun := fun x => π (g x)
      map_zero' := (he _ 0 (H 0)).trans (map_zero π)
      map_one' := (he _ 1 (H 1)).trans (map_one π)
      map_add' x z := (he _ (g x + g z) (by rw [H, Pi.add_apply, H, H])).trans (map_add π _ _)
      map_mul' x z := (he _ (g x * g z) (by rw [H, Pi.mul_apply, H, H])).trans (map_mul π _ _)
      commutes' t := (he _ (algebraMap K _ t) (H _)).trans (π.commutes t) }
  exact ⟨y, i, AlgHom.ext fun a => he (g (a y)) a (H _)⟩

def Vanishes {M : Type} [Field M] (v : Order M) (x : M) : Prop :=
  x = 0 ∨ ∃ a : Additive Mˣ, a.toMul.val = x ∧ 0 < v.val a

def upstairs : Order L := ⟨ord, u, disc.uniformizer⟩

theorem positive {M : Type} [Field M] [Algebra K M] (v : Order M) (hv : IntegralOrder v)
    (i : M →ₐ[K] L) (x : M) :
    Vanishes upstairs (i x) ↔ Vanishes v x := by
  have pos (a : Additive Mˣ) : 0 < ord (pull i a) ↔ 0 < v.val a := by
    by_cases h : ∀ a, twist (i a) = i a
    · rw [fixed_order _ _ h (regular_of_integral i v hv)]
      omega
    · push Not at h
      rw [moved_order _ _ h (regular_of_integral i v hv)]
  by_cases hx : x = 0
  · simp [hx, Vanishes]
  let a := Additive.ofMul (Units.mk0 x hx)
  constructor
  · rintro (e | ⟨w, hw, hp⟩)
    · exact Or.inl (i.injective (e.trans (map_zero i).symm))
    · have eq : w = pull i a := Additive.ext (Units.ext hw)
      exact Or.inr ⟨a, rfl, (pos a).mp (eq ▸ hp : 0 < upstairs.val (pull i a))⟩
  · rintro (e | ⟨w, hw, hp⟩)
    · exact (hx e).elim
    · exact Or.inr ⟨pull i w, congrArg i hw, (pos w).mpr hp⟩

end Liu1912.LocalFactors
