module

public import CurveSliceSection
public import CurveKostantInverse

/-! Global inverse to the slice construction. No compatibility
of the inverse with weights or diagram automorphisms is assumed. -/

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
    (hk : K.IsKostant) (H : Section η π d σ deck F)

def Slice.unpack (i : J) (x) : Hit.Coeff π d (S i) (F.U x) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
  K.decode hk (H.h x) i

variable [Finite P.weylGroup]

def Slice.fromSection (i : J) : Hit.Component (δ i) π d σ deck F (grade i + 1) where
  coeff := K.unpack hk H i
  equiv := by
    intro x a l
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
    let r : Γ(Z, d ⁻¹ᵁ F.U x) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ F.U x) :=
      ⟨deckMap σ (stable_preimage σ d deck (F.U x)) a, deck_constants π d _ σ deck a⟩
    exact K.decode_equivariant hk (H.h x) r a (H.equiv x a) i l
  weight := by
    intro x y U hU e f u hu l
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U y)).toAlgebra
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    let p : Γ(Z, d ⁻¹ᵁ F.U x) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ U) :=
      ⟨(DifferentialAtlas.res (d.preimage_mono e)).hom, restrict_constants _ _⟩
    let q : Γ(Z, d ⁻¹ᵁ F.U y) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ U) :=
      ⟨(DifferentialAtlas.res (d.preimage_mono f)).hom, restrict_constants _ _⟩
    exact K.decode_weighted hk (H.h x) (H.h y) p q (d.app U u.val)
      (H.weight x y U hU e f u hu) i l

def Slice.sectionEquiv (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π) :
    (∀ i, Hit.Component (δ i) π d σ deck F (grade i + 1)) ≃ Section η π d σ deck F where
  toFun := K.toSection
  invFun := fun h i => K.fromSection hk h i
  left_inv h := by
    funext i
    suffices ∀ a b : Hit.Component (δ i) π d σ deck F (grade i + 1),
        (∀ x, a.coeff x = b.coeff x) → a = b by
      apply this
      intro x
      let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
      exact congrFun (K.decode_image hk (fun j => (h j).coeff x)) i
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ e
    have : a = b := funext e
    subst b
    rfl
  right_inv h := by
    suffices ∀ a b : Section η π d σ deck F, (∀ x, a.h x = b.h x) → a = b by
      apply this
      intro x
      let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
      exact K.image_decode hk (h.h x)
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ e
    have : a = b := funext e
    subst b
    rfl

end Liu1912.Cartan.Based.Kostant
