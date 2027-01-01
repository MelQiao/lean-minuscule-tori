module

public import CurvePairInterface

/-! Recover Cartan tensors from the tautological polynomial maps. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {D : Data O d} {A : Deck D (σ.comp (Based.diagram η)) (fun g => deck (Based.diagram η g))}
    (C : Coordinates η π deck A)

theorem Coordinates.onWeyl (i : Chart O) (b : weylRing P) :
    C.t i b.val = D.j i (C.h i b) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
  exact congr($((C.product i).w.symm).hom b)

variable [IsAffineHom d] (cov : ∀ x : X, ∃ i, x ∈ O i) (U : X.Opens)

theorem Data.coeff_base (D : Data O d) (i : Chart O) (a : Γ(X, i.S)) :
    D.coeff cov U i (D.j i (d.app i.S a)) = (D.q cov U).app i.S a := by
  have h : d.app i.S ≫ D.j i ≫ D.coeff cov U i = (D.q cov U).app i.S := by
    rw [D.coeff_aux, ← Scheme.Hom.comp_appLE (D.toZ cov U) d i.S _ (D.domZ cov U i.S)]
    exact (show ∀ (j k : D.V cov U ⟶ X), j = k → ∀ e,
      j.appLE i.S (k ⁻¹ᵁ i.S) e = k.app i.S from
      by rintro j _ rfl e; exact Scheme.Hom.appLE_eq_app _) _ _ (D.toZ_base cov U) _
  exact congr($(h).hom a)

namespace Coordinates

theorem coeff_constant (i : Chart O) (a : ℂ) :
    D.coeff cov U i (C.t i (algebraMap ℂ (Functions M) a)) =
      constants (D.q cov U ≫ π) (D.q cov U ⁻¹ᵁ i.S) a := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
  let b := algebraMap ℂ (weylRing P) a
  have h : C.h i b = d.app i.S (constants π i.S a) := by
    exact ((C.h i).commutes a).trans (DFunLike.congr_fun (constant_pullback π d i.S) a)
  rw [show algebraMap ℂ (Functions M) a = b.val from rfl, C.onWeyl, h, D.coeff_base,
    constant_pullback]
  rfl

def polynomial (i : Chart O) :
    letI := (constants (D.q cov U ≫ π) (D.q cov U ⁻¹ᵁ i.S)).toAlgebra
    Functions M →ₐ[ℂ] Γ(D.V cov U, D.q cov U ⁻¹ᵁ i.S) :=
  letI := (constants (D.q cov U ≫ π) (D.q cov U ⁻¹ᵁ i.S)).toAlgebra
  { toRingHom := (C.t i ≫ D.coeff cov U i).hom
    commutes' := C.coeff_constant cov U i }

variable [Module.Finite ℂ M]

def tensor (i : Chart O) : tensors (N := N) π (D.q cov U) i.S :=
  letI := (constants (D.q cov U ≫ π) (D.q cov U ⁻¹ᵁ i.S)).toAlgebra
  (cartanPoint P _).symm (C.polynomial cov U i)

theorem section_eq (i : Chart O) :
    sectionMap P π (D.q cov U) i.S (C.tensor cov U i) =
      (C.t i ≫ D.coeff cov U i).hom := by
  let _ := (constants (D.q cov U ≫ π) (D.q cov U ⁻¹ᵁ i.S)).toAlgebra
  exact congrArg AlgHom.toRingHom ((cartanPoint P _).apply_symm_apply (C.polynomial cov U i))

theorem evaluate_eq (i : Chart O) (v : M) :
    evaluate P π (D.q cov U) i.S (C.tensor cov U i) v =
      D.coeff cov U i (C.t i (SymmetricAlgebra.ι ℂ M v)) := by
  rw [← section_linear, C.section_eq]
  rfl

theorem tensor_move (i : Chart O) (g : GroupOf η) (v : M) :
    deckMap (A.τ cov U) (stable_preimage _ _ (A.τ_base cov U) i.S) g
      (evaluate P π (D.q cov U) i.S (C.tensor cov U i) v) =
    evaluate P π (D.q cov U) i.S (C.tensor cov U i) ((symmetries η g⁻¹).weightEquiv v) := by
  rw [C.evaluate_eq, C.evaluate_eq, ← C.linear]
  exact congr($(A.coeff_action cov U i g).hom (C.t i (SymmetricAlgebra.ι ℂ M v))).symm

end Coordinates
end Liu1912.Cartan.Based.PairGlue
