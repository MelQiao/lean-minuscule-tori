module

public import CurveSliceSection
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Detect the discriminant condition for f₋ + h directly on the
diagram cover. Étale pullback preserves and reflects every level of
the maximal ideal filtration, not just vanishing at a point. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas
open IsLocalRing

theorem etale_order {X Z : Scheme.{0}} (d : Z ⟶ X) [Etale d]
    (U : X.Opens) (x : X) (hx : x ∈ U) (z : Z) (e : d z = x) (a : Γ(X, U)) (n : ℕ) :
    Z.presheaf.germ (d ⁻¹ᵁ U) z (show d z ∈ U by rwa [e]) (d.app U a) ∈
      maximalIdeal (Z.presheaf.stalk z) ^ n ↔
    X.presheaf.germ U x hx a ∈ maximalIdeal (X.presheaf.stalk x) ^ n := by
  subst x
  let R := X.presheaf.stalk (d z)
  let B := Z.presheaf.stalk z
  let _ := (d.stalkMap z).hom.toAlgebra
  have : IsLocalHom (algebraMap R B) := d.toLRSHom.prop z
  have : Algebra.EssFiniteType R B := LocallyOfFiniteType.stalkMap d z
  have : Algebra.FormallyUnramified R B := FormallyUnramified.stalkMap d z
  have : Module.FaithfullyFlat R B :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap d z) (d.toLRSHom.prop z)
  rw [← d.germ_stalkMap_apply]
  change X.presheaf.germ U (d z) hx a ∈
    (maximalIdeal B ^ n).comap (algebraMap R B) ↔ _
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R), ← Ideal.map_pow,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {G : Subgroup (A ≃ₗ[ℂ] A)} {t : N →ₗ[ℂ] A}
    {J : Type} [Fintype J] {S : J → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {grade : J → ℕ} {δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i)}
    (K : Slice η G t grade δ)
    (h : ∀ i, Hit.Component (δ i) π d σ deck F (grade i + 1))
    [Fintype R]

def Slice.diamond : Prop :=
  ∀ x (z : Z) (e : d z = x.val),
    Z.presheaf.germ (d ⁻¹ᵁ F.U x) z (show d z ∈ F.U x by rw [e]; exact F.mem x)
      (K.disc h x) ∉ maximalIdeal (Z.presheaf.stalk z) ^ 2

variable [AlgebraicGeometry.Surjective d] [Etale d]

theorem Slice.simple (hd : K.diamond h) : (K.toSection h).simple := by
  intro x b eq hm
  obtain ⟨z, e⟩ := AlgebraicGeometry.Surjective.surj (f := d) x.val
  apply hd x z e
  rw [← K.disc_identity h x, ← eq]
  exact (etale_order d _ _ (F.mem x) z e b 2).mpr hm

omit [AlgebraicGeometry.Surjective d] in
theorem Slice.diamond_of_simple (D : Discriminant (K.toSection h))
    (hs : (K.toSection h).simple) : K.diamond h := by
  intro x z e hm
  apply hs x (D.coeff x) (D.pull x)
  rw [← K.disc_identity h x, ← D.pull] at hm
  exact (etale_order d _ _ (F.mem x) z e _ 2).mp hm

end Liu1912.Cartan.Based.Kostant
