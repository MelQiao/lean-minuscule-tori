module

public import CurveWeights
public import AffineSource
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Pass from a reflection given as a Weyl conjugate in the geometric group
to its actual permutation on the labelled minuscule set. No faithfulness
of the whole group on a chosen orbit is required. -/

@[expose] public section
namespace Liu1912.Table

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}
    (hl : T.LocalData) {G : Type} [Group G] [MulAction G (Fin n)]
    (a : Fin r → G) (ha : ∀ i j, a i • j = T.s i j)

include hl ha in
theorem reflection_of_conjugate (i : Fin r) {w : G}
    (hw : w ∈ Subgroup.closure (Set.range a)) :
    T.Reflection (fun j => (w * a i * w⁻¹) • j) := by
  have hi (l : Fin r) (j : Fin n) : (a l)⁻¹ • j = T.s l j := by
    rw [inv_smul_eq_iff, ha, hl.invol]
  induction hw using Subgroup.closure_induction_left with
  | one =>
    simp only [one_mul, inv_one, mul_one, ha]
    exact Reflection.simple i
  | mul_left g hg y _ ih =>
    obtain ⟨l, rfl⟩ := hg
    have e : (fun j : Fin n => (a l * y * a i * (a l * y)⁻¹) • j) =
        T.s l ∘ (fun j : Fin n => (y * a i * y⁻¹) • j) ∘ T.s l := by
      funext j
      simp only [mul_inv_rev, mul_smul, ha, hi, Function.comp_apply]
    rw [e]
    exact Reflection.conj l ih
  | inv_mul_cancel g hg y _ ih =>
    obtain ⟨l, rfl⟩ := hg
    have e : (fun j : Fin n => ((a l)⁻¹ * y * a i * ((a l)⁻¹ * y)⁻¹) • j) =
        T.s l ∘ (fun j : Fin n => (y * a i * y⁻¹) • j) ∘ T.s l := by
      funext j
      simp only [mul_inv_rev, mul_smul, inv_inv, ha, hi, Function.comp_apply]
    rw [e]
    exact Reflection.conj l ih

/-- The reflection class in the Weyl subgroup of the deck group. -/
def IsReflection {G : Type} [Group G] (simple : Fin r → G) (s : G) : Prop :=
  ∃ (i : Fin r) (w : G), w ∈ Subgroup.closure (Set.range simple) ∧ s = w * simple i * w⁻¹

include hl ha in
theorem branch_of_reflection {s : G} (hs : IsReflection a s) :
    s ≠ 1 ∧ ∃ b : Branch T, ∀ j, s • j = b.s j := by
  obtain ⟨i, w, hw, rfl⟩ := hs
  let b : Branch T := ⟨hl, _, reflection_of_conjugate hl a ha i hw⟩
  refine ⟨?_, b, fun _ => rfl⟩
  obtain ⟨j, hj⟩ := Fibre.Affine.reflection_moves b
  intro e
  exact hj (show (w * a i * w⁻¹) • j = j by rw [e, one_smul])

end Liu1912.Table
