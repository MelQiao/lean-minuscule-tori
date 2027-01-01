module

public import CurveRootFree

/-! The simple generators give precisely the image of the Weyl group.
Identify the complex relation space with the actual coweight space
when the roots span. The proof of faithfulness uses the positive
chamber argument, independently of the minuscule representation. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {R M N : Type} [Fintype R] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsCrystallographic] [P.IsReduced] (B : P.Base) {l : ℕ} (ι : Fin l ≃ B.support)

variable {G : Type} [Group G] (φ : P.weylGroup →* G)

theorem full_image :
    φ.range = Subgroup.closure (Set.range (walls φ B ι)) := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨⟨g, hg⟩, rfl⟩
    induction hg using RootPairing.weylGroup.induction with
    | mem a =>
      obtain ⟨i, w, hw, eq⟩ := reflection φ B ι a
      change mirror φ a ∈ _
      rw [eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hw (Subgroup.subset_closure ⟨i, rfl⟩))
        (Subgroup.inv_mem _ hw)
    | one =>
      change φ 1 ∈ _
      rw [map_one]
      exact Subgroup.one_mem _
    | mul x y hx hy h₁ h₂ =>
      change φ (⟨x, hx⟩ * ⟨y, hy⟩) ∈ _
      rw [map_mul]
      exact Subgroup.mul_mem _ h₁ h₂
  · rintro _ ⟨i, rfl⟩
    exact ⟨RootPairing.weylGroup.ofIdx P (ι i), rfl⟩

include B ι in
theorem perm_faithful : Function.Injective P.weylGroupToPerm := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  have h : g ∈ Subgroup.closure (Set.range (walls (MonoidHom.id P.weylGroup) B ι)) := by
    rw [← full_image]
    exact ⟨g, rfl⟩
  apply preserve_positive (MonoidHom.id P.weylGroup) B ι (by intro a b; rfl) g h
  intro a
  change B.IsPos (P.weylGroupToPerm g a) ↔ B.IsPos a
  rw [show P.weylGroupToPerm g = 1 from hg]
  exact Iff.rfl
def canonicalInstance : Roots R (walls (MonoidHom.id P.weylGroup) B ι) := by
  letI := Finite.of_injective _ (perm_faithful B ι)
  exact roots (MonoidHom.id P.weylGroup) B ι (by intro a b; rfl)

omit [Fintype R] [P.IsCrystallographic] [P.IsReduced] in
theorem transpose (g : P.weylGroup) (y : N) (a : R) :
    P.root' (g • a) y = P.root' a (g.val.coweightMap y) := by
  have h := congrArg (fun f : Module.Dual ℂ M => f (P.root a))
    (RootPairing.Hom.weight_coweight_transpose_apply P P y g.val.toHom)
  change P.toLinearMap (g.val.weightMap (P.root a)) y = _ at h
  rw [RootPairing.Hom.root_weightMap_apply] at h
  exact h

omit [P.IsCrystallographic] [P.IsReduced] in
theorem coordinates (y : N) :
    (fun a => P.root' a y) ∈ space (relations P) :=
  coordinate_equations (P := P) (P.toLinearMap.flip y).toAddMonoidHom

include B ι in
theorem actual_coweight_free (g : P.weylGroup) (y : N)
    (reg : ∀ a, P.root' a y ≠ 0)
    (fix : (g⁻¹ : P.weylGroup).val.coweightMap y = y) : g = 1 := by
  suffices g⁻¹ = 1 from inv_eq_one.mp this
  have hw : g⁻¹ ∈ Subgroup.closure (Set.range (walls (MonoidHom.id P.weylGroup) B ι)) := by
    rw [← full_image]
    exact ⟨_, rfl⟩
  apply (canonicalInstance B ι).free g⁻¹ hw _ (coordinates y) reg
  intro a
  rw [transpose, fix]

variable [P.IsRootSystem]
omit [P.IsReduced] in
include B in
theorem regular_nonempty : ∃ y : N, ∀ a, P.root' a y ≠ 0 := by
  let τ := B.toWeightBasis.constr ℂ (fun _ => (1 : ℂ))
  obtain ⟨y, e⟩ := P.flip.toPerfPair.surjective τ
  have ht (a : R) : τ (P.root a) = (B.height a : ℂ) := by
    apply RootPairing.Base.induction_add (b := B) a
    · intro i hi
      rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, hi]
      rw [show B.height (P.reflectionPerm i i) = -B.height i from B.height_reflectionPerm_self i, Int.cast_neg]
    · intro i hi
      rw [B.height_one_of_mem_support hi, ← B.toWeightBasis_apply ⟨i, hi⟩]
      simp only [τ, Module.Basis.constr_basis, Int.cast_one]
    · intro i j k h ih hj
      rw [B.height_add h, h, map_add, ih, B.height_one_of_mem_support hj,
        ← B.toWeightBasis_apply ⟨j, hj⟩]
      simp only [τ, Module.Basis.constr_basis, Int.cast_one, Int.cast_add]
  refine ⟨y, fun a => ?_⟩
  change P.flip.toPerfPair y (P.root a) ≠ 0
  rw [e, ht]
  exact_mod_cast B.height_ne_zero a

omit [P.IsReduced] in
include B in
theorem coordinates_iff {x : R → ℂ} :
    x ∈ space (relations P) ↔ ∃! y : N, ∀ a, P.root' a y = x a := by
  refine ⟨fun hx => ?_, ?_⟩
  · let τ := B.toWeightBasis.constr ℂ (fun j => x j)
    obtain ⟨y, e⟩ := P.flip.toPerfPair.surjective τ
    have aux (i) (hi : i ∈ B.support) : τ (P.root i) = x i := by
      rw [← B.toWeightBasis_apply ⟨i, hi⟩]
      exact Module.Basis.constr_basis _ _ _ _
    refine ⟨y, fun a => ?_, fun z hz => ?_⟩
    · change P.flip.toPerfPair y (P.root a) = _
      rw [e]
      apply RootPairing.Base.induction_add (b := B) a _ aux
      · intro i j k h ih hj
        rw [h, map_add, ih, aux j hj, Liu1912.Cartan.Based.add hx h]
      · intro i hi
        rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, hi, opposite hx]
    · apply P.flip.toPerfPair.injective
      rw [e]
      apply B.toWeightBasis.ext
      intro i
      rw [B.toWeightBasis_apply, aux _ i.property]
      exact hz i
  · rintro ⟨y, eq, _⟩
    rw [← funext eq]
    exact coordinates y

end Liu1912.Cartan.Based
