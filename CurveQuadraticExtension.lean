module

public import SheetSplit
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The concrete even subfield used by the comparison really is a
quadratic Galois extension, with precisely the specified conjugation. -/

@[expose] public section
noncomputable section
namespace Liu1912.Quadratic
open LocalFactors.Cover

def evenOdd : (K × K) →ₗ[K] L where
  toFun x := x.1 • (1 : L) + x.2 • u.toMul.val
  map_add' x y := by
    change (x.1.val + y.1.val) * (1 : L) + (x.2.val + y.2.val) * u.toMul.val =
      x.1.val * 1 + x.2.val * u.toMul.val + (y.1.val * 1 + y.2.val * u.toMul.val)
    rw [add_mul, add_mul, add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_assoc]

theorem evenOdd_bijective : Function.Bijective evenOdd := by
  constructor
  · apply (injective_iff_map_eq_zero evenOdd).mpr
    rintro ⟨a, b⟩ h
    change a • (1 : L) + b • u.toMul.val = 0 at h
    have e := congrArg involution h
    rw [map_add, map_smul, map_one, map_smul, map_zero] at e
    have hh : b • (involution u.toMul.val - u.toMul.val) = 0 := by
      have h' := add_left_cancel (e.trans h.symm)
      change b.val * _ = _
      rw [mul_sub]
      exact sub_eq_zero.mpr h'
    have hb := (smul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr moved_parameter)
    rw [hb, zero_smul, add_zero] at h
    change a.val * 1 = 0 at h
    rw [mul_one] at h
    exact Prod.ext (Subtype.ext h) hb
  · intro z
    obtain ⟨a, b, hz⟩ := expand z
    exact ⟨(a, b), hz.symm⟩

theorem quadratic : Algebra.IsQuadraticExtension K L where
  finrank_eq_two' := by
    rw [← (LinearEquiv.ofBijective evenOdd evenOdd_bijective).finrank_eq,
      Module.finrank_prod, Module.finrank_self]

theorem charZero_L : CharZero L :=
  charZero_of_injective_ringHom (HahnSeries.C : ℂ →+* L).injective

theorem charZero_K : CharZero K := by
  have := charZero_L
  exact (algebraMap K L).charZero

theorem quadratic_galois : IsGalois K L := by
  have := quadratic
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos
    ((Algebra.IsQuadraticExtension.finrank_eq_two K L).symm ▸ (by decide : 0 < 2))
  have := charZero_K
  have : Algebra.IsSeparable K L := inferInstance
  exact Algebra.IsQuadraticExtension.isGalois K L

theorem galois_elements (g : L ≃ₐ[K] L) : g = 1 ∨ g = involution := by
  have := quadratic
  have := quadratic_galois
  have hc : Nat.card (L ≃ₐ[K] L) = 2 :=
    (IsGaloisGroup.card_eq_finrank (L ≃ₐ[K] L) K L).trans
      (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  have h := (Nat.card_eq_two_iff' (1 : L ≃ₐ[K] L)).mp hc
  by_cases hg : g = 1
  · exact .inl hg
  exact .inr (h.unique hg fun e => moved_parameter (DFunLike.congr_fun e _))

end Liu1912.Quadratic
