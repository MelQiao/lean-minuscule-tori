module

public import CurveCartanTensor
public import CurveDiagramDescend

/-! Polynomial functions on an actual Cartan section in a frame of ω.
Checking deck equivariance on the linear coordinates suffices. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)
variable {X V : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (q : V ⟶ X) (S : X.Opens)

abbrev tensors :=
  letI := (constants (q ≫ π) (q ⁻¹ᵁ S)).toAlgebra
  N ⊗[ℂ] Γ(V, q ⁻¹ᵁ S)

variable [Module.Finite ℂ M]

def sectionMap (t : tensors (N := N) π q S) : Functions M →+* Γ(V, q ⁻¹ᵁ S) :=
  letI := (constants (q ≫ π) (q ⁻¹ᵁ S)).toAlgebra
  (cartanPoint P _ t).toRingHom

def evaluate (t : tensors (N := N) π q S) (v : M) : Γ(V, q ⁻¹ᵁ S) :=
  letI := (constants (q ≫ π) (q ⁻¹ᵁ S)).toAlgebra
  cartanForm P _ t v

theorem section_linear (t : tensors (N := N) π q S) (v : M) :
    sectionMap P π q S t (SymmetricAlgebra.ι ℂ M v) = evaluate P π q S t v := by
  let _ := (constants (q ≫ π) (q ⁻¹ᵁ S)).toAlgebra
  exact eval_form P _ t v

variable {G : Type} [Group G] (τ : G →* Aut V) (base : ∀ g, (τ g).asIso.hom ≫ q = q)

theorem deck_constants (g : G) (z : ℂ) :
    deckMap τ (stable_preimage τ q base S) g (constants (q ≫ π) (q ⁻¹ᵁ S) z) =
      constants (q ≫ π) (q ⁻¹ᵁ S) z := by
  rw [constant_pullback π q S]
  let _ := (q.app S).hom.toAlgebra
  let _ := deckAction τ (stable_preimage τ q base S)
  have := deck_scalar τ q base S
  have he := smul_comm g⁻¹ (constants π S z) (1 : Γ(V, q ⁻¹ᵁ S))
  rw [Algebra.smul_def, Algebra.smul_def, smul_one, mul_one] at he
  change deckMap τ (stable_preimage τ q base S) g⁻¹⁻¹ _ = _ at he
  rwa [inv_inv] at he

theorem section_move (χ : G →* P.Aut) (t : tensors (N := N) π q S)
    (g : G) (linear : ∀ v, deckMap τ (stable_preimage τ q base S) g (evaluate P π q S t v) =
      evaluate P π q S t ((χ g⁻¹).weightEquiv v)) (b : Functions M) :
    deckMap τ (stable_preimage τ q base S) g (sectionMap P π q S t b) =
      sectionMap P π q S t (transport (χ g⁻¹) b) := by
  let _ := (constants (q ≫ π) (q ⁻¹ᵁ S)).toAlgebra
  let j : Γ(V, q ⁻¹ᵁ S) →ₐ[ℂ] Γ(V, q ⁻¹ᵁ S) :=
    ⟨deckMap τ (stable_preimage τ q base S) g, deck_constants π q S τ base g⟩
  let a := cartanPoint P _ t
  have e : j.comp a = a.comp (transport (χ g⁻¹)) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    change j (a (SymmetricAlgebra.ι ℂ M v)) = a (transport _ (SymmetricAlgebra.ι ℂ M v))
    rw [transport_linear]
    unfold a
    rw [eval_form, eval_form]
    exact linear v
  exact DFunLike.congr_fun e b

end Liu1912.Cartan.Based
