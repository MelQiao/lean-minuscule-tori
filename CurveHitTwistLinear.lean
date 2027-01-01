module

public import CurveHitTwistGlue

/-! Left deck convention. The diagonal action on V-valued functions
uses inverse pullback. The comparison commutes with complex scalars. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

section
variable {Δ V B : Type} [Group Δ] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup B] [Module ℂ B]
    (δ : Δ →* (V ≃ₗ[ℂ] V)) (τ : Δ → B →ₗ[ℂ] B)

theorem diagonal_iff (t : V ⊗[ℂ] B) :
    (∀ g, (τ g).lTensor V t = (δ g).toLinearMap.rTensor B t) ↔
    (∀ g, TensorProduct.map (δ g).toLinearMap (τ g⁻¹) t = t) := by
  have move (g : Δ) :
      TensorProduct.map (δ g).toLinearMap (τ g⁻¹) t =
        (δ g).toLinearMap.rTensor B ((τ g⁻¹).lTensor V t) := by
    induction t using TensorProduct.inductionOn with
    | tmul v b => rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have undo (g : Δ) (s : V ⊗[ℂ] B) :
      (δ g).toLinearMap.rTensor B ((δ g⁻¹).toLinearMap.rTensor B s) = s := by
    induction s using TensorProduct.inductionOn with
    | tmul v b =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change δ g (δ g⁻¹ v) ⊗ₜ[ℂ] b = _
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  constructor
  · intro h g
    rw [move, h, undo]
  · intro h g
    have hh := h g⁻¹
    rw [move, inv_inv] at hh
    exact (undo g _).symm.trans (congrArg ((δ g).toLinearMap.rTensor B) hh)

end

variable {X Z : Scheme.{0}} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) {d : Z ⟶ X}
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d)
    (n : ℕ) (U : X.Opens) [Module.Finite ℂ V]

def associatedFixedEquiv :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    associated δ π σ deck U ≃ {t : V ⊗[ℂ] Γ(Z, d ⁻¹ᵁ U) // ∀ g,
      TensorProduct.map (δ g).toLinearMap (deckAlg π σ deck U g⁻¹).toLinearMap t = t} :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  (associatedTensorEquiv δ π σ deck U).trans (Equiv.subtypeEquiv (Equiv.refl _)
    (diagonal_iff δ (fun g => (deckAlg π σ deck U g).toLinearMap)))

omit [Module.Finite ℂ V] in
theorem line_constant (d : Z ⟶ X) (z : ℂ) (a : Line π d n U) :
    letI := (d.app U).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants π U).toAlgebra
    constants π U z • a = z • a := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [smul_add, smul_add, ha, hb]
  | tmul b m =>
    rw [smul_tmul', smul_tmul', Algebra.smul_def, Algebra.smul_def]
    change (d.app U (constants π U z) * b) ⊗ₜ[Γ(X, U)] m =
      (constants (d ≫ π) (d ⁻¹ᵁ U) z * b) ⊗ₜ[Γ(X, U)] m
    rw [constant_pullback]
    rfl

omit [Module.Finite ℂ V] in
theorem tests_smul {A B M : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra ℂ B]
    [AddCommGroup M] [Module A M] {τ : Δ → B →ₐ[ℂ] B}
    {base : ∀ g a, τ g (algebraMap A B a) = algebraMap A B a}
    (c : A) (u : M ⊗[A] equivCoeff δ τ base) (l : Module.Dual ℂ V) :
    tests (c • u) l = c • tests u l := by
  simp only [tests, LinearMap.coe_mk, AddHom.coe_mk, map_smul]

set_option backward.isDefEq.respectTransparency false in
def compareTwistLinear :
    letI := (d.app U).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants π U).toAlgebra
    letI := Module.compHom (Twist δ π σ deck n U) (constants π U)
    Twist δ π σ deck n U →ₗ[ℂ] Form π d n V U := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := Module.compHom (Twist δ π σ deck n U) (constants π U)
  refine { toFun := compareTwist δ π σ deck n, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    rw [← (test V (Line π d n U)).injective.eq_iff, map_add, LinearMap.ext_iff]
    intro l
    rw [LinearMap.add_apply, compareTwist_spec, compareTwist_spec, compareTwist_spec]
    exact tests_add a b l
  · intro z a
    rw [RingHom.id_apply, ← (test V (Line π d n U)).injective.eq_iff,
      map_smul, LinearMap.ext_iff]
    intro l
    rw [LinearMap.smul_apply, compareTwist_spec, compareTwist_spec, ← line_constant π n U d z]
    change tests (constants π U z • a) l = _
    exact tests_smul δ _ a l

def equivariantForms :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    Submodule ℂ (Form π d n V U) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  refine {
    carrier := {t | ∀ g, pull π σ deck n g t = act π n d (δ g) t}
    zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb g
    unfold pull act
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (ha g) (hb g)
  · intro g
    unfold pull act
    rw [map_zero, map_zero]
  · intro c a ha g
    unfold pull act
    rw [map_smul, map_smul]
    exact congrArg (c • ·) (ha g)

variable {π U} {W : X.Opens}

def twistLinearEquiv (v : DifferentialFrame π W) (e : U ≤ W) (hU : IsAffineOpen U) :
    letI := (d.app U).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants π U).toAlgebra
    letI := Module.compHom (Twist δ π σ deck n U) (constants π U)
    Twist δ π σ deck n U ≃ₗ[ℂ] equivariantForms δ π σ deck n U := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := Module.compHom (Twist δ π σ deck n U) (constants π U)
  exact LinearEquiv.ofBijective
    ((compareTwistLinear δ π σ deck n U).codRestrict (equivariantForms δ π σ deck n U)
      (compareTwist_equiv δ σ deck n v e hU))
    ⟨fun _ _ h => compareTwist_injective δ σ deck n v e hU (congrArg Subtype.val h), by
      rintro ⟨t, ht⟩
      obtain ⟨s, hs⟩ := compareTwist_onto δ σ deck n v e hU t ht
      exact ⟨s, Subtype.ext hs⟩⟩

end Liu1912.Cartan.Based.Hit
