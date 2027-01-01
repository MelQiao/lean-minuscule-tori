module

public import CurveQuotientDescChart

/-! Construction 19.3(2). The glued scheme is the categorical quotient
of the labelled cover by the diagonal action. The target is an arbitrary
scheme. The group and label set are finite, and the original map is affine. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite

variable {X Y Z : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

/-- The maps from all the copies of the cover are jointly epimorphic. -/
theorem label_ext {u v : quotient ρ f hf I ⟶ Z}
    (e : ∀ j, label ρ f hf j ≫ u = label ρ f hf j ≫ v) : u = v := by
  refine Scheme.Cover.hom_ext (cover ρ f hf I) _ _ fun U => ?_
  change X.affineOpens at U
  refine localLabel_ext ρ f hf U fun j => ?_
  change localLabel ρ f hf U.1 j ≫ chart ρ f hf I U ≫ u =
    localLabel ρ f hf U.1 j ≫ chart ρ f hf I U ≫ v
  rw [← ι_label_assoc, ← ι_label_assoc, e]

set_option backward.isDefEq.respectTransparency false in
theorem localLabel_transition {U V : X.AffineZariskiSite} (i : U ⟶ V) (j : I) :
    localLabel ρ f hf U.1 j ≫ (glueData ρ f hf I).functor.map i =
      Y.homOfLE (f.preimage_mono (toOpens_mono i.1.1)) ≫ localLabel ρ f hf V.1 j := by
  have h : (glueData ρ f hf I).functor.map i ≫ chart ρ f hf I V = chart ρ f hf I U :=
    colimit.w (glueData ρ f hf I).functor i
  rw [← cancel_mono (chart ρ f hf I V), Category.assoc, h, Category.assoc,
    ← ι_label, ← ι_label, Scheme.homOfLE_ι_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms out of the quotient are precisely families of maps out of
the cover that are invariant under simultaneous transport of point and label. -/
theorem existsUnique_desc (k : I → (Y ⟶ Z))
    (hk : ∀ g j, (ρ g).asIso.hom ≫ k (g • j) = k j) :
    ∃! q : quotient ρ f hf I ⟶ Z, ∀ j, label ρ f hf j ≫ q = k j := by
  choose q hq using fun U : X.affineOpens => (local_existsUnique_desc ρ f hf U k hk).exists
  let c : Cocone (glueData ρ f hf I).functor := {
    pt := Z
    ι := {
      app := q
      naturality := by
        intro U V i
        change (glueData ρ f hf I).functor.map i ≫ q V = q U ≫ 𝟙 Z
        rw [Category.comp_id]
        refine localLabel_ext ρ f hf U fun j => ?_
        rw [← Category.assoc, localLabel_transition, Category.assoc, hq,
          Scheme.homOfLE_ι_assoc, hq]
    }
  }
  let l : quotient ρ f hf I ⟶ Z := colimit.desc _ c
  have h (U : X.affineOpens) : chart ρ f hf I U ≫ l = q U := colimit.ι_desc c U
  have fac (j : I) : label ρ f hf j ≫ l = k j := by
    refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _
      (.comap (iSup_affineOpens_eq_top X) f.base.1)) _ _ fun U => ?_
    refine (ι_label_assoc ρ f hf U j l).trans ?_
    rw [h]
    exact hq U j
  exact ⟨l, fac, fun t ht => label_ext ρ f hf fun j => (ht j).trans (fac j).symm⟩

/-- Descent in schemes over the original base follows by joint epimorphy. -/
theorem existsUnique_desc_over (p : Z ⟶ X) (k : I → (Y ⟶ Z)) (hp : ∀ j, k j ≫ p = f)
    (hk : ∀ g j, (ρ g).asIso.hom ≫ k (g • j) = k j) :
    ∃! q : quotient ρ f hf I ⟶ Z, q ≫ p = toBase ρ f hf I ∧ ∀ j, label ρ f hf j ≫ q = k j := by
  obtain ⟨q, hq, he⟩ := existsUnique_desc ρ f hf k hk
  refine ⟨q, ⟨label_ext ρ f hf ?_, hq⟩, fun t ht => he t ht.2⟩
  intro j
  rw [← Category.assoc, hq, hp, label_toBase]

theorem label_epi [MulAction.IsPretransitive G I] (j : I) : Epi (label ρ f hf j) := by
  constructor
  intro Z u v e
  apply label_ext ρ f hf
  intro i
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G j i
  rw [← cancel_epi (ρ g).asIso.hom, ← Category.assoc, ← Category.assoc, label_deck, e]

end Liu1912.CurveQuotient
