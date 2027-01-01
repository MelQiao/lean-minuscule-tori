module

public import CurveHitComponent
public import CurveSliceWeight
public import CurveHitDisc

/-! The inputs are individual twisted differential sections as in
Set-up 19.1(b)(ii), and the linear data used in the polynomial
f₋ + h. The Weyl-quotient gluing rules are conclusions. -/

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
    (h : ∀ i, Hit.Component (δ i) π d σ deck F (grade i + 1))

def Slice.localImage (x) : characteristic P π d (F.U x) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
  K.image (fun i => (h i).coeff x)

def Slice.toSection : Section η π d σ deck F where
  h := K.localImage h
  equiv := by
    intro x a b
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
    let r : Γ(Z, d ⁻¹ᵁ F.U x) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ F.U x) :=
      ⟨deckMap σ (stable_preimage σ d deck (F.U x)) a, deck_constants π d _ σ deck a⟩
    exact K.equivariant (fun i => (h i).coeff x) r a (fun i => (h i).equiv x a) b
  weight := by
    intro x y U hU e f u hu n b hb
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U y)).toAlgebra
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    let l : Γ(Z, d ⁻¹ᵁ F.U x) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ U) :=
      ⟨(DifferentialAtlas.res (d.preimage_mono e)).hom, restrict_constants _ _⟩
    let r : Γ(Z, d ⁻¹ᵁ F.U y) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ U) :=
      ⟨(DifferentialAtlas.res (d.preimage_mono f)).hom, restrict_constants _ _⟩
    change r (K.image (fun i => (h i).coeff y) b) =
      (d.app U u.val) ^ n * l (K.image (fun i => (h i).coeff x) b)
    rw [K.image_map _ l]
    exact K.weighted _ _ r _ (fun i => (h i).weight x y U hU e f u hu) b hb

variable [Fintype R]

def Slice.disc (x) : Γ(Z, d ⁻¹ᵁ F.U x) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
  K.liePoint (fun i => (h i).coeff x) (K.C.extend (weylDisc P))

theorem Slice.disc_identity (x) : (K.toSection h).h x (weylDisc P) = K.disc h x :=
  rfl

omit [Fintype J] in
theorem Slice.disc_on_cartan : restrict P t (K.C.extend (weylDisc P)) =
    ∏ a, linearRoot P a := K.C.restrict_extend _

end Liu1912.Cartan.Based.Kostant
