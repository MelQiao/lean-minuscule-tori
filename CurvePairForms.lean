module

public import CurvePairLinear

/-! The linear transition rule identifies the pulled-back differential
tensors on all double intersections. -/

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
    {D : Data O d} {A : Deck D (σ.comp (diagram η)) (fun g => deck (diagram η g))}
    (C : Coordinates η π deck A)
    [IsAffineHom d] (cov : ∀ x : X, ∃ i, x ∈ O i) (U : X.Opens) [Module.Finite ℂ M]

namespace Coordinates

theorem change_eval {i k : Chart O} (f : i ⟶ k) (v : M) :
    letI := (constants π i.S).toAlgebra
    letI := ((D.q cov U).app i.S).hom.toAlgebra
    (D.V cov U).presheaf.map (homOfLE ((D.q cov U).preimage_mono (Chart.sub f))).op
        (evaluate P π (D.q cov U) k.S (C.tensor cov U k) v) ⊗ₜ[Γ(X, i.S)]
      KaehlerDifferential.D ℂ Γ(X, i.S) (res f (C.frame k).z) =
    evaluate P π (D.q cov U) i.S (C.tensor cov U i) v ⊗ₜ[Γ(X, i.S)]
      KaehlerDifferential.D ℂ Γ(X, i.S) (C.frame i).z := by
  let _ := (constants π i.S).toAlgebra
  let _ := ((D.q cov U).app i.S).hom.toAlgebra
  obtain ⟨u, hu, ht⟩ := C.change f
  have eq : (D.V cov U).presheaf.map
      (homOfLE ((D.q cov U).preimage_mono (Chart.sub f))).op
      (D.coeff cov U k (C.t k (SymmetricAlgebra.ι ℂ M v))) =
      D.coeff cov U i (D.r f (C.t k (SymmetricAlgebra.ι ℂ M v))) :=
    congr($(D.coeff_res cov U f).hom (C.t k (SymmetricAlgebra.ι ℂ M v))).symm
  rw [C.evaluate_eq, C.evaluate_eq, eq, ht v, map_mul, D.coeff_base, hu, ← smul_tmul,
    Algebra.smul_def]
  rfl

theorem overlap [X.IsSeparated] (i j : Chart O) (v : M) :
    let S := i.S ⊓ j.S
    letI := (constants π S).toAlgebra
    letI := (overlapPull (D.q cov U) i.S j.S).toAlgebra
    (D.V cov U).presheaf.map (homOfLE (inf_le_left (a := D.q cov U ⁻¹ᵁ i.S)
          (b := D.q cov U ⁻¹ᵁ j.S))).op
      (evaluate P π (D.q cov U) i.S (C.tensor cov U i) v) ⊗ₜ[Γ(X, S)]
        KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE inf_le_left).op (C.frame i).z) =
    (D.V cov U).presheaf.map (homOfLE (inf_le_right (a := D.q cov U ⁻¹ᵁ i.S)
          (b := D.q cov U ⁻¹ᵁ j.S))).op
      (evaluate P π (D.q cov U) j.S (C.tensor cov U j) v) ⊗ₜ[Γ(X, S)]
        KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE inf_le_right).op (C.frame j).z) := by
  let k : Chart O := ⟨i.src, i.S ⊓ j.S, i.aff.inf j.aff, inf_le_left.trans i.le⟩
  let f : k ⟶ i := homOfLE (show i.S ⊓ j.S ≤ i.S from inf_le_left)
  let g : k ⟶ j := homOfLE (show i.S ⊓ j.S ≤ j.S from inf_le_right)
  exact (C.change_eval cov U f v).trans (C.change_eval cov U g v).symm

end Coordinates
end Liu1912.Cartan.Based.PairGlue
