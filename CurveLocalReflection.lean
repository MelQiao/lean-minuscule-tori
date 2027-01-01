module

public import CurveConjugation
public import CurveCameralDescent

/-! From reflection on the minuscule cocharacters at a geometric generic
point to the stabilizer statement used in Step 2. This does not assume a
quadratic point on the cover, a closed lift, or a deck element at the branch. -/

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

/-- Inputs from Lemma 19.2(3) and Construction 19.3(3). M is used only
as a Galois set. All lifts of conjugation act by the same root reflection
on the minuscule cocharacters. This includes the splitting over L. -/
def ReflectedLabels : Prop :=
  ∀ v : Y.functionField →+* Ω,
    (∀ z, v (genericPull f z) = algebraMap L Ω (baseChange (expansion d z))) →
    ∃ (χ : Fin n → M) (w : Fin n → Fin n), Function.Injective χ ∧
      LabelEquivariant ρ f hf v χ ∧ T.Reflection w ∧
      ∀ γ : Ω ≃ₐ[K] Ω, (∀ z, γ (algebraMap L Ω z) = algebraMap L Ω (twist z)) →
        ∀ i, γ • χ i = χ (w i)

omit [NeZero n] in
theorem split_of_lifts (χ : Fin n → M) (w : Fin n → Fin n)
    (hr : ∀ γ : Ω ≃ₐ[K] Ω, (∀ z, γ (algebraMap L Ω z) = algebraMap L Ω (twist z)) →
        ∀ i, γ • χ i = χ (w i)) :
    letI := closure_instance
    ∀ (γ : Ω ≃ₐ[L] Ω) (i : Fin n), γ.restrictScalars K • χ i = χ i := by
  have := closure_instance
  obtain ⟨_, _⟩ := (show IsGalois L Ω ∧ IsAlgClosure K Ω from closure_tower)
  let σ := involution.liftNormal Ω
  have hs (z : L) : σ (algebraMap L Ω z) = algebraMap L Ω (twist z) :=
    involution.liftNormal_commutes Ω z
  intro γ i
  have h (z : L) : (σ * γ.restrictScalars K) (algebraMap L Ω z) = algebraMap L Ω (twist z) := by
    change σ (γ (algebraMap L Ω z)) = _
    rw [γ.commutes, hs]
  apply MulAction.injective σ
  change σ • (γ.restrictScalars K • χ i) = σ • χ i
  rw [← mul_smul, hr _ h, hr _ hs]

variable [FaithfulSMul G (Fin n)] (π : X ⟶ Spec (.of ℂ)) [Smooth π]
    (hdim : topologicalKrullDim X = 1) (he : EtaleOrbit f ρ)
    (hl : T.LocalData) (labels : ReflectedLabels T ρ f hf x d M)

include π hdim he hl labels in
set_option maxHeartbeats 1600000 in
theorem point_of_reflected_labels :
    ∃ (s : G) (b : Y.functionField →+* L),
      T.Reflection (fun i => s • i) ∧ s ≠ 1 ∧ QuadraticPoint f ρ x d b s := by
  have := closure_instance
  obtain ⟨_, _⟩ := (show IsGalois L Ω ∧ IsAlgClosure K Ω from closure_tower)
  obtain ⟨v, hv⟩ := geometric_lift π f hdim ρ hf he
    ((algebraMap L Ω).comp (baseChange.comp (expansion d)))
  obtain ⟨χ, w, hi, hχ, hw, hr⟩ := labels v hv
  let σ := involution.liftNormal Ω
  have hσ (z : L) : σ (algebraMap L Ω z) = algebraMap L Ω (twist z) :=
    involution.liftNormal_commutes Ω z
  have fix (z) : σ (v (genericPull f z)) = v (genericPull f z) := by
    have e : v (genericPull f z) = algebraMap L Ω (baseChange (expansion d z)) := hv z
    rw [e, hσ, (fixed_iff _).mpr ⟨_, rfl⟩]
  obtain ⟨s, hs, _⟩ := geometric_orbit π f hdim ρ hf he v (σ.toRingEquiv.toRingHom.comp v) fix
  have hw' : Function.Involutive w := (⟨hl, w, hw⟩ : Branch T).inv
  have act (i : Fin n) : s • i = w i := by
    have eq : σ • χ (s • i) = χ i := by
      apply hχ
      intro z
      have := label_surjective ρ f hf (s • i)
      exact (hs (genericPull (label ρ f hf (s • i)) z)).trans
        (DFunLike.congr_fun (generic_label_move ρ f hf v s i) z)
    rw [hr _ hσ] at eq
    exact (hw' _).symm.trans (congrArg w (hi eq))
  have r : T.Reflection (fun i => s • i) := by rw [funext act]; exact hw
  obtain ⟨b, ⟨_, hq⟩, _⟩ := quadratic_point_of_labels π f hdim ρ hf he x d v hv χ hi hχ
    (split_of_lifts M χ w hr) s (fun i => by rw [act, act, hw' i])
    (fun γ h i => by rw [hr γ h, act])
  exact ⟨s, b, r, Table.nontrivial_reflection hl r, hq⟩

variable [IsLocallyNoetherian Y] [Smooth (f ≫ π)] (hx : IsClosed {x}) (hd : ComplexDisc π x d)

include hdim he hl labels hx hd in
theorem one_of_reflected_labels : OneReflection ρ f x T := by
  obtain ⟨s, b, hr, hn, hp, hs⟩ := point_of_reflected_labels T ρ f hf x d M π hdim he hl labels
  obtain ⟨y, hy, h, _⟩ := specialize_point π f hdim ρ hf he x hx d hd b hp s hn hs
  exact ⟨y, s, hy, hr, h⟩

end Liu1912.CurveScheme
