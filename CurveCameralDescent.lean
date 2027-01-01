module

public import CurveGaloisLabels
public import CurveQuadraticExtension

/-! Liu v3, pp. 370–372. Use the splitting and reflection on the
cocharacters attached to the actual generic labels. This route does
not use any conclusion about the stabilizers of the special fibre. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient CurveGlobal Curve Quadratic

variable {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K Ω]
    [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]

theorem closure_tower : IsGalois L Ω ∧ IsAlgClosure K Ω := by
  have := charZero_L
  have := quadratic_galois
  exact ⟨⟨⟩,
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.trans K L Ω⟩⟩

/-- This choice satisfies the scalar tower required for lifting conjugation. -/
theorem closure_instance :
    @IsScalarTower K L (AlgebraicClosure L) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian X] (π : X ⟶ Spec (.of ℂ)) [Smooth π]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsFinite f]
    (hdim : topologicalKrullDim X = 1) {G I : Type} [Group G] [Finite G] [Finite I]
    [MulAction G I] [MulAction.IsPretransitive G I] [FaithfulSMul G I]
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (he : EtaleOrbit f ρ)
    [AlgebraicGeometry.IsIntegral (quotient ρ f hf I)]
    (x : X) (d : completedAt x ≃+* O) (v : Y.functionField →+* Ω)
    (hv : ∀ z, v (genericPull f z) = algebraMap L Ω (baseChange (expansion d z)))
    {M : Type} [MulAction (Ω ≃ₐ[K] Ω) M] (χ : I → M)
    (hi : Function.Injective χ) (hχ : LabelEquivariant ρ f hf v χ)
    (split : ∀ (γ : Ω ≃ₐ[L] Ω) (i : I), γ.restrictScalars K • χ i = χ i)
    (s : G) (hs : ∀ i : I, s • s • i = i)
    (refl : ∀ γ : Ω ≃ₐ[K] Ω,
      (∀ z, γ (algebraMap L Ω z) = algebraMap L Ω (twist z)) → ∀ i, γ • χ i = χ (s • i))

include π hdim he hv hi hχ split hs refl in
set_option maxHeartbeats 800000 in
theorem quadratic_point_of_labels :
    ∃! b : Y.functionField →+* L,
      (∀ z, algebraMap L Ω (b z) = v z) ∧ QuadraticPoint f ρ x d b s := by
  obtain ⟨_, _⟩ := closure_tower (Ω := Ω)
  have fix (γ : Ω ≃ₐ[K] Ω) (z) : γ (v (genericPull f z)) = v (genericPull f z) := by
    have h : algebraMap K Ω (evenField (expansion d z)) =
        algebraMap L Ω (baseChange (expansion d z)) := IsScalarTower.algebraMap_apply K L Ω _
    rw [hv, ← h, γ.commutes]
  have hfix (γ : Ω ≃ₐ[L] Ω) (z) : γ (v z) = v z := by
    have e := label_detects_deck ρ f hf v χ π hdim he hi hχ (γ.restrictScalars K)
      (fix _) 1 (fun i => by rw [one_smul]; exact split γ i) z
    rw [map_one] at e
    exact e.trans (congrArg v (DFunLike.congr_fun genericPull_one z))
  obtain ⟨b, hb, hu⟩ := descend_point v hfix
  refine ⟨b, ⟨hb, fun z => (algebraMap L Ω).injective ((hb _).trans (hv z)), ?_⟩,
    fun c hc => hu c hc.1⟩
  have hγ : ∀ z, involution.liftNormal Ω (algebraMap L Ω z) =
      algebraMap L Ω (twist z) := involution.liftNormal_commutes Ω
  have hr := label_detects_deck ρ f hf v χ π hdim he hi hχ (involution.liftNormal Ω)
    (fix _) s (fun i => by rw [refl _ hγ, hs])
  intro z
  apply (algebraMap L Ω).injective
  rw [hb, ← hr, ← hb, hγ]

end Liu1912.CurveScheme
