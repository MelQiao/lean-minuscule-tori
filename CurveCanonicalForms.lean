module

public import CurveTwistedMove
public import Mathlib.RingTheory.Kaehler.Basic

/-! The line in Construction 19.3 is the cotangent line of X.
Compare the tautological vectors after pulling back Kähler differentials
to V. The unit on an overlap is determined on X itself. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


section
variable {A B D I : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup D] [Module A D] (e e' : A ≃ₗ[A] D)

theorem frame_unit : ∃! u : Aˣ, e u.val = e' 1 := by
  let a := e.symm (e' 1)
  let b := e'.symm (e 1)
  have ab : a * b = 1 := by
    apply e.injective
    rw [mul_comm, ← smul_eq_mul, map_smul, show e a = e' 1 from e.apply_symm_apply _,
      ← map_smul, smul_eq_mul, mul_one]
    exact e'.apply_symm_apply _
  refine ⟨Units.mkOfMulEqOne a b ab, e.apply_symm_apply _, fun u hu => ?_⟩
  exact Units.ext (e.injective (hu.trans (e.apply_symm_apply _).symm))

theorem tensor_transition (f g : I → B)
    (h : ∀ i, f i ⊗ₜ[A] e 1 = g i ⊗ₜ[A] e' 1) :
    ∃ u : Aˣ, e u.val = e' 1 ∧ ∀ i, f i = algebraMap A B u.val * g i := by
  obtain ⟨u, hu, _⟩ := frame_unit e e'
  refine ⟨u, hu, fun i => ?_⟩
  have q := congrArg (fun z : B ⊗[A] D => (TensorProduct.rid A B) (e.symm.toLinearMap.lTensor B z)) (h i)
  simpa only [← hu, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_one, one_mul, Algebra.smul_def] using q

end

structure DifferentialFrame {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (U : X.Opens) where
  z : Γ(X, U)
  basis : ∀ (S : X.Opens) (e : S ≤ U), IsAffineOpen S →
    letI := (constants π S).toAlgebra
    ∃ b : Γ(X, S) ≃ₗ[Γ(X, S)] KaehlerDifferential ℂ Γ(X, S),
      b 1 = KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE e).op z)

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (base : ∀ g, (τ g).asIso.hom ≫ q = q)
    (E : Auxiliary q τ (diagram η) d₀ σ)

section
variable {η π base E} {x y : X} (F : Pair η π base E x) (J : Pair η π base E y)

def Pair.same_form (a : DifferentialFrame π F.U) (b : DifferentialFrame π J.U) : Prop :=
  let S := F.U ⊓ J.U
  letI := (constants π S).toAlgebra
  letI := (overlapPull q F.U J.U).toAlgebra
  ∀ v : M,
    V.presheaf.map (homOfLE (inf_le_left (a := q ⁻¹ᵁ F.U) (b := q ⁻¹ᵁ J.U))).op
      (evaluate P π q F.U F.t v) ⊗ₜ[Γ(X, S)]
        KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE inf_le_left).op a.z) =
    V.presheaf.map (homOfLE (inf_le_right (a := q ⁻¹ᵁ F.U) (b := q ⁻¹ᵁ J.U))).op
      (evaluate P π q J.U J.t v) ⊗ₜ[Γ(X, S)]
        KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE inf_le_right).op b.z)

set_option maxHeartbeats 1000000 in
theorem Pair.change_of_same_form [X.IsSeparated]
    (a : DifferentialFrame π F.U) (b : DifferentialFrame π J.U) (h : F.same_form J a b) :
    F.change J := by
  let _ := (constants π (F.U ⊓ J.U)).toAlgebra
  let _ := (overlapPull q F.U J.U).toAlgebra
  obtain ⟨e, he⟩ := a.basis _ inf_le_left (F.affine.inf J.affine)
  obtain ⟨e', he'⟩ := b.basis _ inf_le_right (F.affine.inf J.affine)
  unfold same_form at h
  dsimp only at h
  rw [← he, ← he'] at h
  obtain ⟨u, _, hu⟩ := tensor_transition e e' _ _ h
  exact ⟨u, hu⟩

end

structure CanonicalFamily (U : X.Opens) where
  pair : ∀ x : X, IsClosed {x} → Pair η π base E x
  frame : ∀ x hx, DifferentialFrame π (pair x hx).U
  form : ∀ x hx y hy, (pair x hx).same_form (pair y hy) (frame x hx) (frame y hy)
  regular : ∀ x hx, x ∈ U ↔ IsUnit (pair x hx).germ
  simple : ∀ x hx, (pair x hx).germ ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2

variable {η π base E} {U : X.Opens} (H : CanonicalFamily η π base E U)

def CanonicalFamily.family [X.IsSeparated] : Family η π base E U where
  pair := H.pair
  change x hx y hy := Pair.change_of_same_form _ _ _ _ (H.form x hx y hy)
  regular := H.regular
  simple := H.simple

end Liu1912.Cartan.Based
