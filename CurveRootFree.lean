module

public import CurveRootChamber

/-! The Weyl group acts freely on regular Cartan vectors. The proof
works in the given group, without assuming faithfulness on the weights. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {R M N : Type} [Fintype R] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {G : Type} [Group G] (φ : P.weylGroup →* G)
variable (B : P.Base) {l : ℕ} (ι : Fin l ≃ B.support)
variable [MulAction G R] (act : ∀ a b, mirror φ a • b = P.reflectionPerm a b)

local notation "W" => Subgroup.closure (Set.range (walls φ B ι))

include act in
theorem stable (g : G) (hg : g ∈ W) (x : R → ℂ) (hx : x ∈ space (relations P)) :
    (fun b => x (g • b)) ∈ space (relations P) := by
  obtain ⟨v, rfl⟩ := exists_word φ B ι hg
  clear hg
  induction v generalizing x with
  | nil => simpa only [word, List.map_nil, List.prod_nil, one_smul] using hx
  | cons i v ih =>
    simp only [word_cons, mul_smul, wall_action φ B ι act]
    exact ih _ (stable_simple hx (ι i).val)

variable [Finite G] [P.IsCrystallographic] [P.IsReduced]

include act in
theorem chamber (x : R → ℂ) (hx : x ∈ space (relations P)) (hr : ∀ a, x a ≠ 0) :
    ∃ (g : G) (_ : g ∈ W) (L : ℂ →+ ℝ), ∀ a : R, B.IsPos a ↔ 0 < L (x (g • a)) := by
  classical
  let _ := Fintype.ofFinite (↥W)
  obtain ⟨L, hL⟩ := real_projection x hr
  let score (w : W) := ∑ a ∈ positives B, L (x (w.val • a))
  obtain ⟨w, _, hmax⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hw := stable φ B ι act w.val w.property x hx
  refine ⟨w.val, w.property, L, chamber_test B hw L ?_⟩
  intro j hj
  obtain ⟨i, hi⟩ := ι.surjective ⟨j, hj⟩
  have hm : mirror φ j ∈ W := Subgroup.subset_closure ⟨i, by rw [walls, hi]⟩
  let v : R → ℝ := fun a => L (x (w.val • a))
  have vs : v (P.reflectionPerm j j) = -v j :=
    (congrArg L (opposite hw j)).trans (map_neg L _)
  have step := hmax (w * ⟨_, hm⟩) (Finset.mem_univ _)
  change ∑ a ∈ positives B, L (x ((w.val * mirror φ j) • a)) ≤ ∑ a ∈ positives B, v a at step
  simp only [mul_smul, act] at step
  change ∑ a ∈ positives B, v (P.reflectionPerm j a) ≤ _ at step
  rw [reflected_sum B v hj vs] at step
  change 0 < v j
  have : v j ≠ 0 := hL _
  exact lt_of_le_of_ne (by linarith only [step]) this.symm

include act in
theorem regular_free (g : G) (hg : g ∈ W) (x : R → ℂ)
    (hx : x ∈ space (relations P)) (hr : ∀ a, x a ≠ 0)
    (hfix : ∀ a, x (g • a) = x a) : g = 1 := by
  obtain ⟨w, hw, L, h⟩ := chamber φ B ι act x hx hr
  have hmem : w⁻¹ * g * w ∈ W :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hw) hg) hw
  have he : w⁻¹ * g * w = 1 := by
    apply preserve_positive φ B ι act _ hmem
    intro a
    rw [h, h a, mul_smul, mul_smul, smul_inv_smul, hfix]
  simpa [mul_assoc] using congrArg (fun a => w * a * w⁻¹) he

/-- Instantiate the full reflection data for a finite reduced crystallographic
root pairing and its Weyl action within the geometric group. -/
def roots (act : ∀ a b, mirror φ a • b = P.reflectionPerm a b) :
    Roots R (walls φ B ι) where
  relations := relations P
  s := mirror φ
  reflection := reflection φ B ι
  involution := mirror_square φ
  opposite := by
    intro a x hx
    rw [act]
    exact opposite hx a
  formula := by
    intro a b
    refine ⟨P.pairingIn ℤ b a, fun x hx => ?_⟩
    rw [act]
    exact formula hx a b
  stable := stable φ B ι act
  free := regular_free φ B ι act

end Liu1912.Cartan.Based
