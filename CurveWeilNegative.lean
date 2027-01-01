module

public import CurveWeilBase
public import Mathlib.Algebra.DualNumber

/-! The unit 1 + ε survives the tensor comparison, although it becomes
trivial under every specialization of the test algebra to the base field. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeilBase
open scoped TensorProduct DualNumber

theorem field_specializations_miss_nilpotents (F : Type) [Field F] :
    ∃ u : (F ⊗[F] F[ε])ˣ, u ≠ 1 ∧ units F F F F[ε] u ≠ 1 ∧
      ∀ p : F[ε] →ₐ[F] F, push F p u = 1 := by
  let e := Algebra.TensorProduct.lid F F[ε]
  let v : F[ε]ˣ := Units.mkOfMulEqOne (1 + ε) (1 - ε) (by
    rw [add_mul, one_mul, mul_sub, mul_one, DualNumber.eps_mul_eps, sub_zero, sub_add_cancel])
  let u := Units.mapEquiv e.symm.toMulEquiv v
  have hu : u.val = 1 ⊗ₜ[F] (1 + ε) := rfl
  have hne : u ≠ 1 := by
    intro h
    have h' := congrArg (fun w : (F ⊗[F] F[ε])ˣ => e w.val) h
    change e (e.symm (1 + ε)) = e 1 at h'
    rw [AlgEquiv.apply_symm_apply, map_one] at h'
    have hs := congrArg TrivSqZeroExt.snd h'
    simp at hs
  refine ⟨u, hne, fun h => hne ((units F F F F[ε]).injective
    (h.trans (map_one _).symm)), ?_⟩
  intro p
  have h : p ε = 0 := by
    have hh : p ε * p ε = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    exact mul_self_eq_zero.mp hh
  apply Units.ext
  change change F F p u.val = 1
  rw [hu, change, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_add, h,
    map_one, add_zero, ← Algebra.TensorProduct.one_def]

end Liu1912.CurveWeilBase
