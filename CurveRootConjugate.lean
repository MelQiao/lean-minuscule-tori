module

public import CurveWeylImage

/-! The Weyl conjugators in a simply laced connected diagram are
constructed in W itself. The action on the minuscule labels need not
be known faithful. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {R M N : Type} [Fintype R] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsCrystallographic] [P.IsReduced] {G : Type} [Group G] (φ : P.weylGroup →* G)
    (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)

omit [Fintype R] [P.IsReduced] in
theorem edge (a b : R) (hab : P.pairingIn ℤ a b = -1) (hba : P.pairingIn ℤ b a = -1) :
    mirror φ b * mirror φ a * mirror φ b = mirror φ a * mirror φ b * mirror φ a := by
  have eq : P.reflectionPerm b a = P.reflectionPerm a b := by
    apply P.root.injective
    rw [P.root_reflectionPerm, P.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ,
      RootPairing.reflection_apply_root' ℤ, hab, hba]
    simp [add_comm]
  rw [← mirror_conj, ← mirror_conj, eq]

def ConnectedEdges (c : Fin r) (ht : Fin r → ℕ) : Prop :=
  ∀ i, i ≠ c → ∃ j, ht j < ht i ∧
    P.pairingIn ℤ (ι i).val (ι j).val = -1 ∧ P.pairingIn ℤ (ι j).val (ι i).val = -1

variable {c : Fin r} {ht : Fin r → ℕ} (path : ConnectedEdges B ι c ht)

local notation "W" => Subgroup.closure (Set.range (walls φ B ι))
local notation "s" => walls φ B ι

include path in
omit [Fintype R] [P.IsReduced] in
theorem transport_simple (i : Fin r) :
    ∃ g ∈ W, g * s c = s i * g := by
  induction i using WellFounded.induction (measure ht).wf with
  | h i ih =>
    by_cases e : i = c
    · exact ⟨1, Subgroup.one_mem _, by simp [e]⟩
    obtain ⟨j, hlt, h₁, h₂⟩ := path i e
    obtain ⟨g, hg, eg⟩ := ih j hlt
    have mem (j) : s j ∈ W := Subgroup.subset_closure ⟨j, rfl⟩
    have h : s j * s i * s j = s i * s j * s i := edge φ _ _ h₁ h₂
    refine ⟨s j * s i * g, Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem j) (mem i)) hg, ?_⟩
    rw [mul_assoc, eg, ← mul_assoc, h]
    simp only [mul_assoc]

include path in
omit [Fintype R] [P.IsReduced] in
theorem transport_reflection (u : G) (hu : Table.IsReflection s u) :
    ∃ g ∈ W, g * s c = u * g := by
  obtain ⟨i, w, hw, rfl⟩ := hu
  obtain ⟨g, hg, he⟩ := transport_simple φ B ι path i
  refine ⟨w * g, Subgroup.mul_mem _ hw hg, ?_⟩
  rw [mul_assoc, he]
  simp only [mul_assoc, inv_mul_cancel_left]

include path in
omit [Fintype R] [P.IsReduced] in
theorem conjugate_in_weyl {u v : G} (hu : Table.IsReflection s u) (hv : Table.IsReflection s v) :
    ∃ g ∈ W, g * u * g⁻¹ = v := by
  obtain ⟨a, ha, ea⟩ := transport_reflection φ B ι path u hu
  obtain ⟨b, hb, eb⟩ := transport_reflection φ B ι path v hv
  refine ⟨b * a⁻¹, Subgroup.mul_mem _ hb (Subgroup.inv_mem _ ha), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply mul_right_cancel (b := a)
  simp only [mul_assoc, ← ea, inv_mul_cancel_left, inv_mul_cancel, mul_one, eb]

end Liu1912.Cartan.Based
