module

public import CurveHitTwist

/-! The natural comparison commutes with every restriction square. On a
differential chart and every affine subopen it is a bijection onto the
equivariant tensors. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct KaehlerDifferential
open DifferentialAtlas

theorem tensorMap_tmul {A B C E D F : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra A B] [Algebra C E] [Algebra ℂ B] [Algebra ℂ E] [Algebra A C]
    [AddCommGroup D] [Module A D] [AddCommGroup F] [Module C F]
    [Module A F] [IsScalarTower A C F]
    (n : ℕ) (f : D →ₗ[A] F) (b : B →ₐ[ℂ] E)
    (square : ∀ a, b (algebraMap A B a) = algebraMap C E (algebraMap A C a))
    (x : B) (m : TensorPower A n D) :
    tensorMap n f b square (x ⊗ₜ[A] m) = b x ⊗ₜ[C] mapPower n f m :=
  TensorProduct.map_tmul (squareMap b square) (mapPower n f) x m

variable {X Z : Scheme.{0}} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) {d : Z ⟶ X}
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (n : ℕ)
    {U S W : X.Opens} [Module.Finite ℂ V]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem compareTwist_res (e : S ≤ U) (t : Twist δ π σ deck n U) :
    compareTwist δ π σ deck n (restrictTwist δ π σ deck n e t) =
      restrictForm π d n V e (compareTwist δ π σ deck n t) := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (d.app S).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := (constants π S).toAlgebra
  let _ := (res e).hom.toAlgebra
  have := restriction_tower π e
  rw [← (test V (Line π d n S)).injective.eq_iff, LinearMap.ext_iff]
  intro l
  rw [restrictForm, test_map, compareTwist_spec, compareTwist_spec]
  unfold restrictTwist
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, tests_add, tests_add, map_add, hx, hy]
  | tmul m x =>
    rw [TensorProduct.map_tmul, tests_tmul, tests_tmul]
    exact (tensorMap_tmul (C := Γ(X, S)) n
      (KaehlerDifferential.map ℂ ℂ Γ(X, U) Γ(X, S))
      (restrictAlg π d e) (res_base d e) (x.val l) m).symm

variable {π} (v : DifferentialFrame π W) (e : U ≤ W) (hU : IsAffineOpen U)

def frameTwist :
    letI := (d.app U).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants π U).toAlgebra
    associated δ π σ deck U ≃ₗ[Γ(X, U)] Twist δ π σ deck n U :=
  letI := (d.app U).hom.toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  letI := (constants π U).toAlgebra
  frameTensor (powerFrame n (baseFrame v e hU)) (associated δ π σ deck U)

set_option backward.isDefEq.respectTransparency false in
theorem compareTwist_frame (x : associated δ π σ deck U) (l : Module.Dual ℂ V) :
    letI := (d.app U).hom.toAlgebra
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    letI := (constants π U).toAlgebra
    test V (Line π d n U) (compareTwist δ π σ deck n (frameTwist δ σ deck n v e hU x)) l =
      writeLine π d n e v (x.val l) := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  rw [compareTwist_spec, frameTwist, frameTensor_apply, tests_tmul, powerFrame_one,
    baseFrame_one]
  rfl

include v e hU in
theorem compareTwist_injective :
    Function.Injective (compareTwist δ π σ deck n (U := U)) := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  intro s t h
  obtain ⟨x, rfl⟩ := (frameTwist δ σ deck n v e hU).surjective s
  obtain ⟨y, rfl⟩ := (frameTwist δ σ deck n v e hU).surjective t
  apply congrArg (frameTwist δ σ deck n v e hU)
  apply Subtype.ext
  apply LinearMap.ext
  intro l
  apply (write_bijective d n v e hU).injective
  rw [← compareTwist_frame δ σ deck n v e hU x, ← compareTwist_frame δ σ deck n v e hU y, h]

include v e hU in
theorem compareTwist_equiv (s : Twist δ π σ deck n U) (g : Δ) :
    pull π σ deck n g (compareTwist δ π σ deck n s) =
      act π n d (δ g) (compareTwist δ π σ deck n s) := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  obtain ⟨x, rfl⟩ := (frameTwist δ σ deck n v e hU).surjective s
  rw [pull, act, equivariance_iff]
  intro l
  rw [compareTwist_frame, compareTwist_frame, deck_write]
  exact congrArg (writeLine π d n e v) (x.property g l)

include v e hU in
theorem compareTwist_onto (t : Form π d n V U)
    (h : ∀ g, pull π σ deck n g t = act π n d (δ g) t) :
    ∃ s, compareTwist δ π σ deck n s = t := by
  let _ := (d.app U).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants π U).toAlgebra
  let a := (lineFrame d n v e hU).symm.toLinearMap.comp (test V (Line π d n U) t)
  have ha (l) : writeLine π d n e v (a l) = test V (Line π d n U) t l := by
    rw [← lineFrame_apply d n v e hU]
    exact (lineFrame d n v e hU).apply_symm_apply _
  have he : a ∈ associated δ π σ deck U := by
    intro g l
    have hh := h g
    rw [pull, act, equivariance_iff] at hh
    apply (write_bijective d n v e hU).injective
    change writeLine π d n e v (deckMap σ _ g (a l)) = writeLine π d n e v (a _)
    rw [← deck_write π σ deck n g, ha, ha, hh]
  refine ⟨frameTwist δ σ deck n v e hU ⟨a, he⟩, ?_⟩
  rw [← (test V (Line π d n U)).injective.eq_iff, LinearMap.ext_iff]
  intro l
  rw [compareTwist_frame]
  exact ha l

def twistEquiv :
    Twist δ π σ deck n U ≃ {t : Form π d n V U //
      ∀ g, pull π σ deck n g t = act π n d (δ g) t} :=
  Equiv.ofBijective (fun s => ⟨compareTwist δ π σ deck n s,
    compareTwist_equiv δ σ deck n v e hU s⟩)
    ⟨fun _ _ h => compareTwist_injective δ σ deck n v e hU (congrArg Subtype.val h), by
      rintro ⟨t, ht⟩
      obtain ⟨s, hs⟩ := compareTwist_onto δ σ deck n v e hU t ht
      exact ⟨s, Subtype.ext hs⟩⟩

end Liu1912.Cartan.Based.Hit
