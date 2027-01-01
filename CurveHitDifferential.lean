module

public import CurveHitComponent
public import CurveHitTensorMap

/-! A single degree n of Set-up 19.1(b) on the diagram cover d : Z → X.
The line is d*Ω_X. Restriction is defined on tensors before choosing frames. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct KaehlerDifferential
open DifferentialAtlas

variable {X Z : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    {U W S T : X.Opens}

abbrev Line (S : X.Opens) :=
  letI := (constants π S).toAlgebra
  letI := (d.app S).hom.toAlgebra
  Γ(Z, d ⁻¹ᵁ S) ⊗[Γ(X, S)] TensorPower Γ(X, S) n Ω[Γ(X, S)⁄ℂ]

abbrev Form (S : X.Opens) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  V ⊗[ℂ] Line π d n S

def restrictAlg (e : S ≤ U) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
    Γ(Z, d ⁻¹ᵁ U) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ S) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  ⟨(res (d.preimage_mono e)).hom, restrict_constants _ _⟩

theorem res_base (e : S ≤ U) (u : Γ(X, U)) :
    res (d.preimage_mono e) (d.app U u) = d.app S (res e u) := by
  have he : res e ≫ d.app S = d.app U ≫ res (d.preimage_mono e) := d.naturality _
  exact congr($(he.symm).hom u)

set_option backward.isDefEq.respectTransparency false in
def restrictLine (e : S ≤ U) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
    Line π d n U →ₗ[ℂ] Line π d n S := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := (constants π S).toAlgebra
  let _ := (d.app U).hom.toAlgebra
  let _ := (d.app S).hom.toAlgebra
  let _ := (res e).hom.toAlgebra
  have := restriction_tower π e
  exact tensorMap (C := Γ(X, S)) n (KaehlerDifferential.map ℂ ℂ Γ(X, U) Γ(X, S))
    (restrictAlg π d e) (res_base d e)

def restrictForm (e : S ≤ U) (t : Form π d n V U) : Form π d n V S :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  (restrictLine π d n e).lTensor V t

def writeLine (e : S ≤ U) (v : DifferentialFrame π U) (a : Γ(Z, d ⁻¹ᵁ S)) :
    Line π d n S :=
  letI := (constants π S).toAlgebra
  letI := (d.app S).hom.toAlgebra
  a ⊗ₜ[Γ(X, S)] purePower Γ(X, S) n (D ℂ Γ(X, S) (res e v.z))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem restrict_write (e : S ≤ U) (k : T ≤ S)
    (v : DifferentialFrame π U) (a : Γ(Z, d ⁻¹ᵁ S)) :
    restrictLine π d n k (writeLine π d n e v a) =
      writeLine π d n (k.trans e) v (res (d.preimage_mono k) a) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ T)).toAlgebra
  let _ := (constants π S).toAlgebra
  let _ := (constants π T).toAlgebra
  let _ := (d.app S).hom.toAlgebra
  let _ := (d.app T).hom.toAlgebra
  let _ := (res k).hom.toAlgebra
  have := restriction_tower π k
  have h := tensorMap_pure (C := Γ(X, T)) n
    (KaehlerDifferential.map ℂ ℂ Γ(X, S) Γ(X, T))
    (restrictAlg π d k) (res_base d k) a (D ℂ Γ(X, S) (res e v.z))
  rw [KaehlerDifferential.map_D] at h
  unfold writeLine
  rw [← res_res k e]
  exact h

variable {π}

def baseFrame (v : DifferentialFrame π U) (e : S ≤ U) (hS : IsAffineOpen S) :
    letI := (constants π S).toAlgebra
    Γ(X, S) ≃ₗ[Γ(X, S)] Ω[Γ(X, S)⁄ℂ] :=
  (v.basis S e hS).choose

theorem baseFrame_one (v : DifferentialFrame π U) (e : S ≤ U) (hS : IsAffineOpen S) :
    letI := (constants π S).toAlgebra
    baseFrame v e hS 1 = D ℂ Γ(X, S) (res e v.z) :=
  (v.basis S e hS).choose_spec

def lineFrame (v : DifferentialFrame π U) (e : S ≤ U) (hS : IsAffineOpen S) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
    Γ(Z, d ⁻¹ᵁ S) ≃ₗ[ℂ] Line π d n S :=
  letI := (constants π S).toAlgebra
  letI := (d.app S).hom.toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  (pullFrame Γ(Z, d ⁻¹ᵁ S) n (baseFrame v e hS)).restrictScalars ℂ

theorem lineFrame_apply (v : DifferentialFrame π U) (e : S ≤ U) (hS : IsAffineOpen S)
    (a : Γ(Z, d ⁻¹ᵁ S)) : lineFrame d n v e hS a = writeLine π d n e v a := by
  let _ := (constants π S).toAlgebra
  let _ := (d.app S).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  rw [lineFrame, LinearEquiv.restrictScalars_apply, pullFrame_apply, baseFrame_one]
  rfl

theorem write_bijective (v : DifferentialFrame π U) (e : S ≤ U) (hS : IsAffineOpen S) :
    Function.Bijective (writeLine π d n e v) := by
  rw [show writeLine π d n e v = ⇑(lineFrame d n v e hS) from
    funext fun a => (lineFrame_apply d n v e hS a).symm]
  exact (lineFrame d n v e hS).bijective

theorem write_iff (v : DifferentialFrame π U) (w : DifferentialFrame π W)
    (e : S ≤ U) (f : S ≤ W) (hS : IsAffineOpen S) (u : Γ(X, S)ˣ)
    (hu : DifferentialAtlas.read w f u.val = DifferentialAtlas.read v e 1)
    (a b : Γ(Z, d ⁻¹ᵁ S)) :
    writeLine π d n e v a = writeLine π d n f w b ↔ b = (d.app S u.val) ^ n * a := by
  let _ := (constants π S).toAlgebra
  let _ := (d.app S).hom.toAlgebra
  unfold DifferentialAtlas.read at hu
  rw [one_smul] at hu
  have h := baseFrame_one w f hS
  rw [← h] at hu
  unfold writeLine
  rw [← h]
  exact transition_iff n (baseFrame w f hS) hu.symm a b

variable [Module.Finite ℂ V]

def coord (v : DifferentialFrame π U) (hU : IsAffineOpen U) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    Form π d n V U ≃ₗ[ℂ] Coeff π d V U :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  (test V (Line π d n U)).trans
    (LinearEquiv.congrRight (lineFrame d n v le_rfl hU).symm)

theorem coord_spec (v : DifferentialFrame π U) (hU : IsAffineOpen U)
    (t : Form π d n V U) (l : Module.Dual ℂ V) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    test V (Line π d n U) t l = writeLine π d n le_rfl v (coord d n V v hU t l) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  rw [← lineFrame_apply d n v le_rfl hU]
  exact ((lineFrame d n v le_rfl hU).apply_symm_apply _).symm

theorem restrict_coord (v : DifferentialFrame π U) (hU : IsAffineOpen U)
    (e : S ≤ U) (t : Form π d n V U) (l : Module.Dual ℂ V) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
    test V (Line π d n S) (restrictForm π d n V e t) l =
      writeLine π d n e v (res (d.preimage_mono e) (coord d n V v hU t l)) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  rw [restrictForm, test_map, coord_spec d n V v hU, restrict_write]

end Liu1912.Cartan.Based.Hit
