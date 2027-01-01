module

public import CurveMinActual

/-! Integral surjectivity in Step 2. Explicit sums of minuscule labels
supply the dual basis of the root lattice. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open FreeAbelianGroup

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r k}
    [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
    (c : Numbered B ι T) (h : T.Checked)

def letters (l : List (Fin n)) : Words (Integral P) :=
  (l.map fun j => of (integralLabels c h j)).sum

theorem evaluate_letters (l : List (Fin n)) (i : Fin r) :
    value P (letters c h l) (P.rootSpanMem ℤ (ι i).val) =
      (l.map fun j => T.label j i).sum := by
  induction l with
  | nil => simp [letters]
  | cons t l ih =>
    have hj : letters c h (t :: l) = of (integralLabels c h t) + letters c h l := by
      simp [letters]
    rw [hj, map_add, LinearMap.add_apply, ih]
    simp only [List.map_cons, List.sum_cons, value, lift_apply_of, integral_label]

include c h in
theorem span (w : Fin r → List (Fin n))
    (hw : ∀ i j, ((w i).map fun t => T.label t j).sum = if i = j then 1 else 0) :
    Function.Surjective (value P) := by
  intro f
  refine ⟨∑ i, f (P.rootSpanMem ℤ (ι i).val) • letters c h (w i), ?_⟩
  apply B.toWeightBasisInt.ext
  intro a
  obtain ⟨i, rfl⟩ := ι.surjective a
  have e : B.toWeightBasisInt (ι i) = P.rootSpanMem ℤ (ι i).val :=
    Subtype.ext (B.coe_toWeightBasisInt_apply _)
  rw [e]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    evaluate_letters, hw, zsmul_eq_mul, Int.cast_id]
  simp [mul_ite]

theorem span_D4 {ι₄ : Fin 4 ≃ B.support} (c₄ : Numbered B ι₄ D4.table) :
    Function.Surjective (value P) :=
  span c₄ Table.checked_D4 #v[[0], [0,2], [3], [1]].get (by decide +kernel)

theorem span_E6 {ι₆ : Fin 6 ≃ B.support} (c₆ : Numbered B ι₆ E6.table) :
    Function.Surjective (value P) :=
  span c₆ Table.checked_E6 #v[[0], [0,15], [0,2], [0,2,4], [1,3], [1]].get (by decide +kernel)

end Liu1912.Cartan.Based.Xmin
