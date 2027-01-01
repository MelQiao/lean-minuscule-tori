module

public import CurveCoequalizer
public import CurveQuotientMove

/-! The same scheme used for all completed comparisons is the
categorical quotient for any equivariantly identified set of labels.
All maps are the maps of schemes out of the original Y. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits CurveScheme CurveFibre
open FreeAbelianGroup

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    {I J : Type} [MulAction G I] [MulAction G J] [Finite G] [Finite I] [IsAffineHom f]
    (e : I ≃ J) (he : ∀ g : G, ∀ i, e (g • i) = g • e i)

def relabel (j : J) : Y ⟶ quotient ρ f hf I := label ρ f hf (e.symm j)

omit [MulAction G J] in
theorem relabel_apply (i : I) : relabel ρ f hf e (e i) = label ρ f hf i := by
  rw [relabel, e.symm_apply_apply]

omit [MulAction G J] in
theorem relabel_base (j : J) : relabel ρ f hf e j ≫ toBase ρ f hf I = f :=
  label_toBase ρ f hf _

include he in
theorem relabel_move (g : G) (j : J) :
    (ρ g).asIso.hom ≫ relabel ρ f hf e (g • j) = relabel ρ f hf e j := by
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [← he, relabel_apply, relabel_apply, label_deck]

include he in
theorem relabel_desc {Z : Scheme.{0}} (k : J → (Y ⟶ Z))
    (hk : ∀ g j, (ρ g).asIso.hom ≫ k (g • j) = k j) :
    ∃! q : quotient ρ f hf I ⟶ Z, ∀ j, relabel ρ f hf e j ≫ q = k j := by
  obtain ⟨u, hu, uniq⟩ := existsUnique_desc ρ f hf (fun i => k (e i))
    (fun g i => by rw [he, hk])
  refine ⟨u, fun j => ?_, fun v hv => uniq v fun i => ?_⟩
  · rw [relabel, hu, e.apply_symm_apply]
  · rw [← relabel_apply ρ f hf e, hv]

include he in
theorem relabel_iso [Finite J] :
    ∃! z : quotient ρ f hf J ≅ quotient ρ f hf I, z.hom ≫ toBase ρ f hf I = toBase ρ f hf J ∧
      ∀ j, label ρ f hf j ≫ z.hom = relabel ρ f hf e j := by
  refine Coequalizer.unique_iso_over ρ f hf _ _ _ (relabel_base ρ f hf e)
    (relabel_move ρ f hf e he) ?_
  intro Z p k hp hk
  obtain ⟨u, hu, uniq⟩ := relabel_desc ρ f hf e he k hk
  refine ⟨u, ⟨label_ext ρ f hf ?_, hu⟩, fun v hv => uniq v hv.2⟩
  intro i
  rw [← Category.assoc, ← relabel_apply ρ f hf e i, hu, hp, relabel_base]

namespace Coequalizer

def relabelProjection : copies J Y ⟶ quotient ρ f hf I :=
  Sigma.desc (f := fun _ : J => Y) (relabel ρ f hf e)

include he in
theorem relabel_diagonal :
    action ρ J ≫ relabelProjection ρ f hf e = forgetG G J Y ≫ relabelProjection ρ f hf e := by
  refine Sigma.hom_ext _ _ fun p => ?_
  unfold action relabelProjection forgetG inc
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
    Sigma.ι_comp_desc, relabel_move ρ f hf e he]

theorem relabel_quotient :
    Nonempty (IsColimit (Cofork.ofπ (relabelProjection ρ f hf e) (relabel_diagonal ρ f hf e he))) := by
  suffices h : ∀ (s : Cofork (action ρ J) (forgetG G J Y)),
      ∃! t : quotient ρ f hf I ⟶ s.pt, relabelProjection ρ f hf e ≫ t = s.π by
    choose t ht hu using h
    exact ⟨Cofork.IsColimit.mk _ t ht hu⟩
  intro s
  let k := fun j : J => inc Y j ≫ s.π
  have hk : ∀ g j, (ρ g).asIso.hom ≫ k (g • j) = k j := by
    intro g j
    have E := congrArg (fun q => inc Y (g, j) ≫ q) s.condition
    unfold inc action forgetG at E
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc] at E
    exact E
  obtain ⟨q, hq, hu⟩ := relabel_desc ρ f hf e he k hk
  refine ⟨q, Sigma.hom_ext _ _ (fun j => ?_), fun t ht => hu t fun j => ?_⟩
  · unfold relabelProjection
    rw [Sigma.ι_comp_desc_assoc, hq]
  · have E := congrArg (fun v => inc Y j ≫ v) ht
    unfold relabelProjection inc at E
    rw [Sigma.ι_comp_desc_assoc] at E
    exact E

end Coequalizer

end Liu1912.CurveQuotient
