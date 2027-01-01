module

public import CurvePairFamilies
public import CurvePairGerm
public import CurveQuotientProper

/-! The smooth model of the regular open maps to the finite pair
scheme over *all* of X. No normality of that finite scheme is assumed. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory CurveScheme CurveSpec Quadratic TensorProduct

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {X Z Y : Scheme.{0}} {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {D : Data O d} {G : Type} [Group G] {σ : G →* Aut Z}
    {deck : ∀ g, (σ g).asIso.hom ≫ d = d} (A : Deck D σ deck)
    [AlgebraicGeometry.IsFinite d] (cov : ∀ x : X, ∃ i, x ∈ O i) (U : X.Opens)
    [AlgebraicGeometry.IsFinite (D.proj cov)]
    [AlgebraicGeometry.IsIntegral X] [X.IsSeparated] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) (hdim : topologicalKrullDim X = 1)
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    [Smooth (f ≫ π)]
    (i : D.V cov U ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) (sq : i ≫ f = D.q cov U)
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (ei : ∀ g, i ≫ (ρ g).asIso.hom = (A.τ cov U g).asIso.hom ≫ i)
    (aux : Y ⟶ Z) (ep : i ≫ aux = D.toZ cov U) (af : aux ≫ d = f)

include π hdim hi sq hf ei ep af in
theorem Deck.extend_pairs :
    ∃! j : Y ⟶ D.total cov, i ≫ j = D.inclusion cov U ∧ j ≫ D.proj cov = f ∧
      j ≫ D.aux cov = aux ∧ ∀ g, (ρ g).asIso.hom ≫ j = j ≫ (A.action cov g).asIso.hom := by
  have dim := dimension_one_of_surjective f hdim
  obtain ⟨j, ⟨e, b, m⟩, u⟩ := auxiliary_extension f ρ π hdim hf
    (MonoidHom.id G) (D.proj cov) (A.action cov) (A.over cov) i hi (A.τ cov U) ei
    (D.inclusion cov U) ((D.over cov U).trans sq.symm) (A.τ_inclusion cov U) dim.le
  have : IsDominant i := ⟨hi⟩
  refine ⟨j, ⟨e, b, ?_, m⟩, fun k hk => u k ⟨hk.1, hk.2.1, hk.2.2.2⟩⟩
  apply ext_of_isDominant_of_isSeparated d _ i
  · rw [← Category.assoc, e, ep]
  · rw [Category.assoc, D.aux_base, b, af]


/- The punctured point determines its specialization on the finite
scheme, even at a point where it does not extend into the regular open. -/
omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsOpenImmersion i] in
theorem Data.unique_specialization {y : Y} (w : completedAt y ≃+* Quadratic.O)
    (j : Y ⟶ D.total cov) (e : i ≫ j = D.inclusion cov U)
    (k : CurveSpec.space L ⟶ D.V cov U) (hk : k ≫ i = puncturedDisc w)
    (a : CurveSpec.space Quadratic.O ⟶ D.total cov) :
    Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ)) ≫ a =
      k ≫ D.inclusion cov U ↔ a = formalDisc w ≫ j := by
  have Ysep : (D.total cov).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (D.proj cov)]
    infer_instance
  have := CurveGlobal.puncture_dominant
  rw [← e, ← Category.assoc, hk, puncturedDisc, Category.assoc]
  exact ⟨ext_of_isDominant _, congrArg _⟩


end Liu1912.Cartan.Based.PairGlue
