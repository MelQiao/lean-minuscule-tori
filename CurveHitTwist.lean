module

public import CurveHitAssociated

/-! Coefficients of the associated bundle, their restrictions, and the
comparison with forms on the diagram cover. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct KaehlerDifferential
open DifferentialAtlas

variable {X Z : Scheme.{0}} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) {d : Z ⟶ X}
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (n : ℕ)
    {U S W : X.Opens}

def associated (U : X.Opens) :
    letI := (d.app U).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    Submodule Γ(X, U) (Coeff π d V U) :=
  letI := (d.app U).hom.toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  equivCoeff δ (deckAlg π σ deck U) (PairGlue.Section.pull_base (σ := σ) (deck := deck) U)

abbrev Power (U : X.Opens) :=
  letI := (constants π U).toAlgebra
  TensorPower Γ(X, U) n Ω[Γ(X, U)⁄ℂ]

abbrev Twist (U : X.Opens) :=
  letI := (d.app U).hom.toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  letI := (constants π U).toAlgebra
  Power π n U ⊗[Γ(X, U)] associated δ π σ deck U

set_option backward.isDefEq.respectTransparency false in
def restrictAssociated (e : S ≤ U) :
    letI := (d.app U).hom.toAlgebra
    letI := (d.app S).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
    associated δ π σ deck U →ₛₗ[(res e).hom] associated δ π σ deck S := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (d.app S).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  refine { toFun := fun x => ⟨(restrictAlg π d e).toLinearMap.comp x.val, ?_⟩
           map_add' := ?_, map_smul' := ?_ }
  · intro g l
    change deckMap σ _ g (res _ (x.val l)) = res _ (x.val _)
    rw [← pull_res (deck := deck) e g]
    exact congrArg (res (d.preimage_mono e)) (x.property g l)
  · intro x y
    apply Subtype.ext
    apply LinearMap.ext
    intro l
    exact map_add (restrictAlg π d e) (x.val l) (y.val l)
  · intro a x
    apply Subtype.ext
    apply LinearMap.ext
    intro l
    change res _ (a • x.val l) = (res e a) • (res (d.preimage_mono e) (x.val l))
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    exact congrArg (fun b => b * res (d.preimage_mono e) (x.val l)) (res_base d e a)

set_option backward.isDefEq.respectTransparency false in
def restrictPower (e : S ≤ U) :
    letI := (constants π U).toAlgebra
    letI := (constants π S).toAlgebra
    Power π n U →ₛₗ[(res e).hom] Power π n S := by
  let _ := (constants π U).toAlgebra
  let _ := (constants π S).toAlgebra
  let _ := (res e).hom.toAlgebra
  have := restriction_tower π e
  exact mapPower (C := Γ(X, S)) n (KaehlerDifferential.map ℂ ℂ Γ(X, U) Γ(X, S))

def restrictTwist (e : S ≤ U) (t : Twist δ π σ deck n U) : Twist δ π σ deck n S :=
  letI := (d.app U).hom.toAlgebra
  letI := (d.app S).hom.toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  letI := (constants π U).toAlgebra
  letI := (constants π S).toAlgebra
  TensorProduct.map (restrictPower π n e) (restrictAssociated δ π σ deck e) t

variable [Module.Finite ℂ V]

def compareTwist (t : Twist δ π σ deck n U) : Form π d n V U :=
  letI := (d.app U).hom.toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  letI := (constants π U).toAlgebra
  (test V (Line π d n U)).symm (tests t)

theorem compareTwist_spec (t : Twist δ π σ deck n U) (l : Module.Dual ℂ V) :
    letI := (d.app U).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants π U).toAlgebra
    test V (Line π d n U) (compareTwist δ π σ deck n t) l = tests t l := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  rw [compareTwist, LinearEquiv.apply_symm_apply]

end Liu1912.Cartan.Based.Hit
