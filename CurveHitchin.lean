module

public import CurveKostantGlue
public import CurveSliceDisc
public import CurveHitAtlasEquiv
public import CurveHitRegular

/-! A finite list of the nonzero graded summands of the Hitchin
base. Each input consists of actual tensors in pullbacks of tensor
powers of Kähler differentials, equivariant on the diagram cover
and equal on common affine subopens. Zero summands may be retained.
Only the inverse construction uses the isomorphism in (19.1). -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas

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
    [∀ i, Module.Finite ℂ (S i)]
    (h : ∀ i, Hit.TensorSection (δ i) π d σ deck F (grade i + 1))

def Slice.characteristicOf : Section η π d σ deck F :=
  K.toSection (fun i => (h i).component)

def Slice.hitEquiv [Finite P.weylGroup] (hk : K.IsKostant)
    (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X) (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π) :
    (∀ i, Hit.TensorSection (δ i) π d σ deck F (grade i + 1)) ≃ Section η π d σ deck F :=
  (Equiv.piCongrRight fun i => Hit.componentEquiv (δ i) π d σ deck F (grade i + 1)).trans
    (K.sectionEquiv hk π d σ deck F)

theorem Slice.hitEquiv_apply [Finite P.weylGroup] (hk : K.IsKostant) :
    K.hitEquiv hk π d σ deck F h = K.characteristicOf h := rfl

variable [Fintype R]

def Slice.HitDiamond : Prop := K.diamond (fun i => (h i).component)

theorem Slice.hit_simple [AlgebraicGeometry.Surjective d] [Etale d] (hs : K.HitDiamond h) :
    (K.characteristicOf h).simple := K.simple _ hs

theorem Slice.diamond_iff [AlgebraicGeometry.Surjective d] [Etale d]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsFinite d]
    (D : Discriminant (K.characteristicOf h)) :
    K.HitDiamond h ↔ ∀ x, X.presheaf.germ (F.U x) x.val (F.mem x) (D.coeff x) ∉
        IsLocalRing.maximalIdeal (X.presheaf.stalk x.val) ^ 2 := by
  refine ⟨fun hs x => K.hit_simple h hs x _ (D.pull x), fun e => ?_⟩
  apply K.diamond_of_simple _ D
  intro x a ha
  have := IsSchemeTheoreticallyDominant.of_isDominant d
  rw [d.app_injective _ (ha.trans (D.pull x).symm)]
  exact e x

theorem Slice.disc_germ [Etale d] (D : Discriminant (K.characteristicOf h))
    (i) (x : X) (hx : x ∈ F.U i) (z : Z) (hz : d z = x) (m : ℕ) :
    Z.presheaf.germ (d ⁻¹ᵁ F.U i) z (show d z ∈ F.U i by rwa [hz])
      (K.disc (fun j => (h j).component) i) ∈ IsLocalRing.maximalIdeal (Z.presheaf.stalk z) ^ m ↔
    X.presheaf.germ (F.U i) x hx (D.coeff i) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ m := by
  have e : d.app (F.U i) (D.coeff i) = K.disc (fun j => (h j).component) i := D.pull i
  rw [← e]
  exact etale_order d _ _ hx z hz _ m

theorem Slice.regular_iff [Etale d] [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.Surjective d] [AlgebraicGeometry.IsFinite d]
    (D : Discriminant (K.characteristicOf h))
    (i) (x : X) (hx : x ∈ F.U i) (z : Z) (hz : d z = x) :
    x ∈ D.regular ↔ IsUnit (Z.presheaf.germ (d ⁻¹ᵁ F.U i) z (show d z ∈ F.U i by rwa [hz])
      (K.disc (fun j => (h j).component) i)) := by
  have e := K.disc_germ h D i x hx z hz 1
  simp only [pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at e
  rw [D.regular_iff i hx]
  exact not_iff_not.mp e.symm

end Liu1912.Cartan.Based.Kostant
