module

public import CurveRootWord

/-! Move a complex regular vector to the positive chamber by first
taking a real projection nonzero on every root value. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function Finset


theorem real_projection {R : Type} [Finite R] (x : R → ℂ) (h : ∀ a, x a ≠ 0) :
    ∃ L : ℂ →+ ℝ, ∀ a, L (x a) ≠ 0 := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun a => -(x a).re / (x a).im)).exists_notMem
  let L := AddMonoidHom.mk' (fun z : ℂ => z.re + c * z.im) (fun z w => by
    rw [Complex.add_re, Complex.add_im]
    ring)
  refine ⟨L, fun a e => ?_⟩
  change (x a).re + c * (x a).im = 0 at e
  by_cases hz : (x a).im = 0
  · apply h a
    apply Complex.ext
    · simpa only [hz, mul_zero, add_zero, Complex.zero_re] using e
    · exact hz
  · exact hc ⟨a, (div_eq_iff hz).mpr (eq_neg_of_add_eq_zero_right e).symm⟩

variable {R M N : Type} [Fintype R] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    (B : P.Base)

def positives : Finset R := by
  classical
  exact univ.filter B.IsPos

theorem mem_positives (a : R) : a ∈ positives B ↔ B.IsPos a := by
  simp [positives]

variable [P.IsCrystallographic] [P.IsReduced]

theorem reflected_sum (v : R → ℝ) {i : R} (hi : i ∈ B.support)
    (he : v (P.reflectionPerm i i) = -v i) :
    ∑ a ∈ positives B, v (P.reflectionPerm i a) = (∑ a ∈ positives B, v a) - 2 * v i := by
  classical
  have hit := (mem_positives B i).mpr (B.isPos_of_mem_support hi)
  let t := (positives B).erase i
  have perm (a) (ha : a ∈ t) : P.reflectionPerm i a ∈ t := by
    obtain ⟨hne, hpos⟩ := mem_erase.mp ha
    have h := ((mem_positives B a).mp hpos).reflectionPerm hi hne
    refine mem_erase.mpr ⟨fun e => ?_, (mem_positives B _).mpr h⟩
    have hn : ¬ B.IsPos (P.reflectionPerm i i) :=
      fun hv => (RootPairing.Base.IsPos.neg_iff_not B i).mp hv (B.isPos_of_mem_support hi)
    apply hn
    rw [show P.reflectionPerm i i = a from
      (congrArg (P.reflectionPerm i) e).symm.trans (P.reflectionPerm_self i a)]
    exact (mem_positives B _).mp hpos
  have h : ∑ a ∈ t, v (P.reflectionPerm i a) = ∑ a ∈ t, v a :=
    sum_bij' (fun a _ => P.reflectionPerm i a) (fun a _ => P.reflectionPerm i a) perm perm
      (fun a _ => P.reflectionPerm_self i a) (fun a _ => P.reflectionPerm_self i a) (fun _ _ => rfl)
  rw [← sum_erase_add _ _ hit, ← sum_erase_add _ v hit, h, he]
  ring

omit [P.IsReduced] in
theorem chamber_test {x : R → ℂ} (hx : x ∈ space (relations P)) (L : ℂ →+ ℝ)
    (hs : ∀ i ∈ B.support, 0 < L (x i)) (a : R) :
    B.IsPos a ↔ 0 < L (x a) := by
  have positive (b : R) (hb : B.IsPos b) : 0 < L (x b) := by
    refine hb.induction_on_add hs ?_
    intro i j k e hi hj
    rw [add hx e, map_add]
    exact add_pos hi (hs j hj)
  refine ⟨positive a, fun h => ?_⟩
  by_contra hn
  have h' := positive _ ((RootPairing.Base.IsPos.neg_iff_not B a).mpr hn)
  change 0 < L (x (P.reflectionPerm a a)) at h'
  rw [opposite hx, map_neg] at h'
  linarith

end Liu1912.Cartan.Based
