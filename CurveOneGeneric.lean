module

public import CurveLocalReflection

/-! The condition on the geometric generic fibre can be checked at any
one lift of the base field point. All extensions of the involution are
still required. Changing the lift also changes the marked reflection. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient CurveGlobal Curve Quadratic
local notation "Ω" => AlgebraicClosure L
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian X] {G : Type} [Group G] [Finite G]
    {n r : ℕ} [NeZero n] {k : ℤ} (T : Table n r k)
    [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
    (ρ : G →* Aut Y) (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f]
    [AlgebraicGeometry.Surjective f] (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
    (x : X) (d : completedAt x ≃+* O) (M : Type) [MulAction (Ω ≃ₐ[K] Ω) M]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π]
    (hdim : topologicalKrullDim X = 1) (he : EtaleOrbit f ρ)
    (hl : T.LocalData) {extra : Fin n → Fin n} (hd : T.Diagram extra)
    (hm : ∀ g : G, T.Move extra (fun j => g • j))
include π hdim he hl hd hm in
set_option maxHeartbeats 1600000 in
theorem one_generic_iff :
    ReflectedLabels T ρ f hf x d M ↔
    ∃ v : Y.functionField →+* Ω,
      (∀ z, v (genericPull f z) = algebraMap L Ω (baseChange (expansion d z))) ∧
      ∃ (χ : Fin n → M) (w : Fin n → Fin n), Function.Injective χ ∧
        LabelEquivariant ρ f hf v χ ∧ T.Reflection w ∧
        ∀ γ : Ω ≃ₐ[K] Ω, (∀ z, γ (algebraMap L Ω z) = algebraMap L Ω (twist z)) →
          ∀ i, γ • χ i = χ (w i) := by
  constructor
  · intro all
    obtain ⟨v, hv⟩ := geometric_lift π f hdim ρ hf he
      ((algebraMap L Ω).comp (baseChange.comp (expansion d)))
    exact ⟨v, hv, all v hv⟩
  · rintro ⟨v, hv, χ, w, hi, hχ, hw, hr⟩ u hu
    obtain ⟨g, hg, _⟩ := geometric_orbit π f hdim ρ hf he v u
      (fun z => (hu z).trans (hv z).symm)
    have eu : u = v.comp (genericPull (ρ g).asIso.hom) := RingHom.ext hg
    have eq (i : Fin n) : generic_label ρ f hf u i = generic_label ρ f hf v (g⁻¹ • i) := by
      rw [eu]
      simpa only [smul_inv_smul] using generic_label_move ρ f hf v g (g⁻¹ • i)
    obtain ⟨w', hw', ew⟩ := Table.Move.transport hl hd (hm g) hw
    refine ⟨fun i => χ (g⁻¹ • i), w', hi.comp (MulAction.injective g⁻¹), ?_, hw', ?_⟩
    · intro γ i j h
      apply hχ
      intro z
      rw [← eq i, ← eq j]
      exact h z
    · intro γ h i
      change γ • χ (g⁻¹ • i) = χ (g⁻¹ • w' i)
      rw [hr γ h, ← smul_inv_smul g i, inv_smul_smul, ← ew, inv_smul_smul]

end Liu1912.CurveScheme

