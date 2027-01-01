module

public import CurveRootLattice

/-! Reflect in an arbitrary root using a word in the chosen simple
reflections. All identities are in the given deck group. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function


variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {G : Type} [Group G] (φ : P.weylGroup →* G)

def mirror (a : R) : G := φ (RootPairing.weylGroup.ofIdx P a)

theorem mirror_inv (a : R) : (mirror φ a)⁻¹ = mirror φ a := by
  unfold mirror
  rw [← map_inv]
  exact congrArg φ (Subtype.ext (RootPairing.Equiv.reflection_inv P a))

theorem mirror_square (a : R) : mirror φ a * mirror φ a = 1 :=
  mul_eq_one_iff_inv_eq.mpr (mirror_inv φ a)

theorem mirror_conj (a b : R) :
    mirror φ (P.reflectionPerm a b) = mirror φ a * mirror φ b * mirror φ a := by
  unfold mirror
  rw [← map_mul, ← map_mul]
  apply congrArg φ
  apply Subtype.ext
  change RootPairing.Equiv.reflection P _ =
    RootPairing.Equiv.reflection P a * RootPairing.Equiv.reflection P b * RootPairing.Equiv.reflection P a
  apply RootPairing.Equiv.weightHom_injective P
  simp only [map_mul, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv, P.reflection_reflectionPerm]

theorem mirror_opposite (a : R) : mirror φ (P.reflectionPerm a a) = mirror φ a := by
  rw [mirror_conj, mirror_square, one_mul]

variable (B : P.Base) {l : ℕ} (ι : Fin l ≃ B.support)

def walls : Fin l → G := fun i => mirror φ (ι i).val

variable [Finite R] [P.IsCrystallographic] [P.IsReduced]

theorem reflection (a : R) : Table.IsReflection (walls φ B ι) (mirror φ a) := by
  apply RootPairing.Base.induction_reflect (b := B) a
  · intro j h
    rwa [mirror_opposite]
  · intro j hj
    obtain ⟨i, hi⟩ := ι.surjective ⟨j, hj⟩
    exact ⟨i, 1, Subgroup.one_mem _, by rw [one_mul, inv_one, mul_one, walls, hi]⟩
  · rintro j k ⟨i, w, hw, e⟩ hk
    obtain ⟨b, hb⟩ := ι.surjective ⟨k, hk⟩
    have hmem : mirror φ k ∈ Subgroup.closure (Set.range (walls φ B ι)) :=
      Subgroup.subset_closure ⟨b, by rw [walls, hb]⟩
    refine ⟨i, mirror φ k * w, Subgroup.mul_mem _ hmem hw, ?_⟩
    simp only [mirror_conj, e, mul_inv_rev, mirror_inv, mul_assoc]

variable [MulAction G R] (act : ∀ a b, mirror φ a • b = P.reflectionPerm a b)

include act in
omit [Finite R] [P.IsCrystallographic] [P.IsReduced] in
theorem wall_action (i : Fin l) (a : R) :
    walls φ B ι i • a = P.reflectionPerm (ι i).val a := act _ _

include act in
omit [Finite R] [P.IsCrystallographic] [P.IsReduced] in
theorem intertwine (a b : R) :
    mirror φ (mirror φ a • b) * mirror φ a = mirror φ a * mirror φ b := by
  rw [act, mirror_conj, mul_assoc, mirror_square, mul_one]

omit [Finite R] [P.IsCrystallographic] [P.IsReduced] [MulAction G R] in
theorem wall_inverse (i : Fin l) : (walls φ B ι i)⁻¹ = walls φ B ι i :=
  mirror_inv φ _

end Liu1912.Cartan.Based
