module

public import CurveHitTensor
public import Mathlib.Tactic.NormNum

/-! The overlap direction, the zero-dimensional summand and an
order-three action on a disconnected cover. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit.Checks
open TensorProduct

theorem square_direction :
    (1 : ℂ) ⊗ₜ[ℂ] purePower ℂ 2 (2 : ℂ) =
      (4 : ℂ) ⊗ₜ[ℂ] purePower ℂ 2 (1 : ℂ) ∧
    (1 : ℂ) ⊗ₜ[ℂ] purePower ℂ 2 (2 : ℂ) ≠
      (1 / 4 : ℂ) ⊗ₜ[ℂ] purePower ℂ 2 (1 : ℂ) := by
  have h := transition_iff 2 (LinearEquiv.refl ℂ ℂ)
    (show (2 : ℂ) = (2 : ℂ) • (LinearEquiv.refl ℂ ℂ) 1 by simp) (1 : ℂ)
  change ∀ b : ℂ, _ = b ⊗ₜ[ℂ] purePower ℂ 2 (1 : ℂ) ↔ b = (2 : ℂ) ^ 2 * 1 at h
  rw [h, ne_eq, h]
  norm_num

theorem rank_zero (V B : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Subsingleton V] [AddCommGroup B] [Module ℂ B] (t : V ⊗[ℂ] B) :
    t = 0 ∧ ∀ l, test V B t l = 0 := by
  have h : t = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul v b => rw [Subsingleton.elim v 0, zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨h, fun l => by rw [h, map_zero, LinearMap.zero_apply]⟩

abbrev Plane := ℂ × ℂ
abbrev Sheets := ℂ × ℂ × ℂ

def rotate : Plane ≃ₗ[ℂ] Plane where
  toFun v := (-v.2, v.1 - v.2)
  invFun v := (v.2 - v.1, -v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp <;> ring
  map_smul' z v := by ext <;> simp [mul_sub]

def cyclePull : Sheets →ₐ[ℂ] Sheets where
  toFun a := (a.2.1, a.2.2, a.1)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def orbit : Module.Dual ℂ Plane →ₗ[ℂ] Sheets where
  toFun l := (l (1, 0), l (0, 1), l (-1, -1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotate_three (v : Plane) : rotate (rotate (rotate v)) = v := by
  ext <;> simp [rotate]
  ring

theorem cyclic_direction :
    let t := (test Plane Sheets).symm orbit
    cyclePull.toLinearMap.lTensor Plane t = rotate.toLinearMap.rTensor Sheets t ∧
    cyclePull.toLinearMap.lTensor Plane t ≠ rotate.symm.toLinearMap.rTensor Sheets t := by
  dsimp only
  rw [equivariance_iff, ne_eq, equivariance_iff, LinearEquiv.apply_symm_apply]
  constructor
  · intro l
    change (l (0, 1), l (-1, -1), l (1, 0)) =
      (l (rotate (1, 0)), l (rotate (0, 1)), l (rotate (-1, -1)))
    simp [rotate]
  · intro h
    have hf := congrArg Prod.fst (h (LinearMap.fst ℂ ℂ ℂ))
    change (0 : ℂ) = (rotate.symm (1, 0)).1 at hf
    norm_num [rotate] at hf

end Liu1912.Cartan.Based.Hit.Checks
