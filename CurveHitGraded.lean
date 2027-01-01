module

public import CurveHitBasis

/-! Assemble a finite list of graded summands, retaining the full
multiplicity space in each degree. In a zero-dimensional summand the
only section is zero. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct
open scoped DirectSum

variable {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X} {n : ℕ}
    {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {δ : Δ →* (V ≃ₗ[ℂ] V)}

instance basisSectionZero : Zero (BasisSection δ π d σ deck n) where
  zero :=
    { form := fun _ _ _ => 0
      equiv := by
        intro U _ _ _
        let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
        unfold pull act
        rw [map_zero, map_zero]
      agree := by
        intro U _ _ W _ _ S _ _ _
        let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
        let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
        let _ := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
        unfold restrictForm
        rw [map_zero, map_zero] }

theorem BasisSection.zero_of_subsingleton [Subsingleton V]
    (b : BasisSection δ π d σ deck n) : b = 0 := by
  apply BasisSection.ext
  funext U hU v
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  change b.form U hU v = (0 : V ⊗[ℂ] Line π d n U)
  induction b.form U hU v using TensorProduct.inductionOn with
  | tmul x y => rw [Subsingleton.elim x 0, zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

variable {I : Type} [Fintype I] (S : I → Type) [∀ i, AddCommGroup (S i)]
    [∀ i, Module ℂ (S i)] [∀ i, Module.Finite ℂ (S i)]
    (grade : I → ℕ) (δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i))
    (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X) (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d)
    [CompactSpace X] [X.IsSeparated] (F : DifferentialAtlas π)

def gradedEquiv :
    (Π₀ i, BasisSection (δ i) π d σ deck (grade i + 1)) ≃
      (∀ i, Component (δ i) π d σ deck F (grade i + 1)) :=
  DFinsupp.equivFunOnFintype.trans
    (Equiv.piCongrRight fun i => basisEquiv (δ i) π d σ deck F (grade i + 1))

theorem graded_coeff (b : Π₀ i, BasisSection (δ i) π d σ deck (grade i + 1))
    (i : I) (x : DifferentialAtlas.ClosedPoint X) :
    (gradedEquiv S grade δ π d σ deck F b i).coeff x =
      coord d (grade i + 1) (S i) (F.frame x) (F.affine x)
        ((b i).form (F.U x) (F.affine x) (F.frame x)) := rfl

end Liu1912.Cartan.Based.Hit
