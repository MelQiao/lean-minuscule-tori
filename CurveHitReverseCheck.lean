module

public import CurveKostant

/-! Logical test for the optional reverse direction in the abstract
Slice interface. Killing the inclusions leaves all covariance laws in
place but makes the characteristic independent of the tuple. This is
not a principal slice and says nothing against Kostant's theorem. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {A : Type} [AddCommGroup A] [Module ℂ A]
    {G : Subgroup (A ≃ₗ[ℂ] A)} {t : N →ₗ[ℂ] A}
    {J : Type} [Fintype J] {S : J → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {grade : J → ℕ} {δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i)}
    (K : Slice η G t grade δ)

def Slice.zeroInclusions : Slice η G t grade δ :=
  { K with
    inc := fun _ => 0
    high := by intros; simp
    stable := by intros; simp }

theorem Slice.zeroInclusions_constant (x y : Tuple S ℂ) :
    K.zeroInclusions.image x = K.zeroInclusions.image y := by
  have h : K.zeroInclusions.atLie x = K.zeroInclusions.atLie y := by
    apply LinearMap.ext
    intro l
    rw [Slice.atLie_apply, Slice.atLie_apply]
    simp [zeroInclusions]
  rw [image, image, liePoint, liePoint, h]

theorem Slice.zeroInclusions_notKostant [Nontrivial (Tuple S ℂ)] :
    ¬ K.zeroInclusions.IsKostant := by
  intro hk
  obtain ⟨x, y, hne⟩ := exists_pair_ne (Tuple S ℂ)
  exact hne ((K.zeroInclusions.image_bijective hk ℂ).injective
    (K.zeroInclusions_constant x y))

end Liu1912.Cartan.Based.Kostant
