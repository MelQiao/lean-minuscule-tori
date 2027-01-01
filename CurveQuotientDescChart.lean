module

public import CurveQuotientDescAffine
public import CurveQuotientPoints

/-! The local maps to the spectrum of diagonal invariants satisfy
categorical descent, even for an intransitive set of labels. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme Fibre.Affine

variable {X Y Z : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I]

theorem localLabel_app (U : X.Opens) (j : I)
    (a : Γ(Spec (ring ρ f hf I U), ⊤)) :
    (f ⁻¹ᵁ U).topIso.hom ((localLabel ρ f hf U j).appTop a) =
      ((Scheme.ΓSpecIso (ring ρ f hf I U)).hom a).val j := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let φ : ring ρ f hf I U ⟶ Γ(Y, f ⁻¹ᵁ U) :=
    CommRingCat.ofHom (projection G j).toRingHom
  have eq : (localLabel ρ f hf U j).appTop ≫ (f ⁻¹ᵁ U).topIso.hom =
      (Scheme.ΓSpecIso (ring ρ f hf I U)).hom ≫ φ := by
    change ((f ⁻¹ᵁ U).toSpecΓ ≫ Spec.map φ).appTop ≫ _ = _
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.Opens.toSpecΓ_appTop_assoc,
      Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality]
  exact congrArg (fun t : Γ(Spec (ring ρ f hf I U), ⊤) ⟶ Γ(Y, f ⁻¹ᵁ U) => t a) eq

theorem resLE_top {U V : Y.Opens} (p : Y ⟶ Y) (e : V ≤ p ⁻¹ᵁ U)
    (a : Γ(U, ⊤)) :
    V.topIso.hom ((p.resLE U V e).appTop a) = p.appLE U V e (U.topIso.hom a) := by
  have h := congrArg Scheme.Hom.appTop (Scheme.Opens.toSpecΓ_SpecMap_appLE p U V e)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Scheme.Opens.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality_assoc, Category.assoc,
    cancel_epi] at h
  have eq : (p.resLE U V e).appTop ≫ V.topIso.hom = U.topIso.hom ≫ p.appLE U V e := by
    rw [← cancel_epi U.topIso.inv, ← Category.assoc, ← h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact congrArg (fun t : Γ(U, ⊤) ⟶ Γ(Y, V) => t a) eq

theorem localLabel_appTop_ext (U : X.Opens)
    (a b : Γ(Spec (ring ρ f hf I U), ⊤))
    (e : ∀ j : I, (localLabel ρ f hf U j).appTop a = (localLabel ρ f hf U j).appTop b) :
    a = b := by
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (ring ρ f hf I U)).hom).injective
  apply Subtype.ext
  funext j
  rw [← localLabel_app, ← localLabel_app, e]

theorem localLabel_appTop_lift (U : X.Opens) (a : I → Γ((f ⁻¹ᵁ U).toScheme, ⊤))
    (e : ∀ g j, ((ρ g).asIso.hom.resLE (f ⁻¹ᵁ U) (f ⁻¹ᵁ U)
      (stable_preimage ρ f hf U g)).appTop (a (g • j)) = a j) :
    ∃ b : Γ(Spec (ring ρ f hf I U), ⊤), ∀ j, (localLabel ρ f hf U j).appTop b = a j := by
  let b : ring ρ f hf I U := ⟨fun j => (f ⁻¹ᵁ U).topIso.hom (a j), by
    intro g
    funext j
    change (ρ g⁻¹).asIso.hom.appLE _ _ (stable_preimage ρ f hf U g⁻¹)
      ((f ⁻¹ᵁ U).topIso.hom (a (g⁻¹ • j))) = (f ⁻¹ᵁ U).topIso.hom (a j)
    rw [← resLE_top, e]⟩
  refine ⟨(Scheme.ΓSpecIso _).inv b, fun j => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ U).topIso.hom).injective
  rw [localLabel_app, Iso.inv_hom_id_apply]

section
attribute [local instance 2000] diagonal diagonal_smul
attribute [local instance] diagonal_comm

theorem projection_integral (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Finite G] (j : I) :
    (projection G (A := A) (B := B) j).toRingHom.IsIntegral := by
  have h : Algebra.IsIntegral (invariant G A B I) (I → B) := Algebra.IsInvariant.isIntegral _ _ G
  exact RingHom.IsIntegral.trans (algebraMap (invariant G A B I) (I → B))
    (Pi.evalRingHom (fun _ : I => B) j) (algebraMap_isIntegral_iff.mpr h)
    (RingHom.isIntegral_of_surjective _ fun x => ⟨fun _ => x, rfl⟩)
end

variable [Finite G] [IsAffineHom f]

theorem localLabel_integral (U : X.affineOpens) (j : I) :
    IsIntegralHom (localLabel ρ f hf U.1 j) := by
  let _ := (f.app U.1).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U.1)
  have := deck_scalar ρ f hf U.1
  let φ : ring ρ f hf I U.1 ⟶ Γ(Y, f ⁻¹ᵁ U.1) :=
    CommRingCat.ofHom (projection G j).toRingHom
  have : IsIntegralHom (Spec.map φ) :=
    IsIntegralHom.SpecMap_iff.mpr (projection_integral (G := G) Γ(X, U.1) Γ(Y, f ⁻¹ᵁ U.1) j)
  change IsIntegralHom ((U.2.preimage f).isoSpec.hom ≫ Spec.map φ)
  infer_instance

variable [Finite I]

theorem localLabel_jointly_surjective (U : X.affineOpens) (z : Spec (ring ρ f hf I U.1)) :
    ∃ i : I, ∃ y, localLabel ρ f hf U.1 i y = z := by
  obtain ⟨y, i, hy, h⟩ := exists_label ρ f hf (chart ρ f hf I U z)
  have hz : chart ρ f hf I U z ∈ toBase ρ f hf I ⁻¹ᵁ U.1 := by
    rw [toBase_preimage ρ f hf I U]
    exact ⟨z, rfl⟩
  have hy' : y ∈ f ⁻¹ᵁ U.1 := show f y ∈ U.1 by rw [hy]; exact hz
  refine ⟨i, ⟨y, hy'⟩, (chart ρ f hf I U).isOpenEmbedding.injective ?_⟩
  exact (label_local ρ f hf U ⟨y, hy'⟩ i).symm.trans h

theorem localLabel_ext (U : X.affineOpens) {u v : Spec (ring ρ f hf I U.1) ⟶ Z}
    (e : ∀ i : I, localLabel ρ f hf U.1 i ≫ u = localLabel ρ f hf U.1 i ≫ v) : u = v := by
  have : IsAffine (f ⁻¹ᵁ U.1).toScheme := U.2.preimage f
  exact Descent.hom_ext (D := fun _ => (f ⁻¹ᵁ U.1).toScheme) (localLabel ρ f hf U.1)
    (localLabel_jointly_surjective ρ f hf U)
    (Descent.sections_ext _ (localLabel_appTop_ext ρ f hf U.1)) e

theorem local_existsUnique_desc (U : X.affineOpens) (k : I → (Y ⟶ Z))
    (hk : ∀ g j, (ρ g).asIso.hom ≫ k (g • j) = k j) :
    ∃! q : Spec (ring ρ f hf I U.1) ⟶ Z,
      ∀ j, localLabel ρ f hf U.1 j ≫ q = (f ⁻¹ᵁ U.1).ι ≫ k j := by
  have : IsAffine (f ⁻¹ᵁ U.1).toScheme := U.2.preimage f
  let σ (g : G) := (ρ g).asIso.hom.resLE (f ⁻¹ᵁ U.1) (f ⁻¹ᵁ U.1) (stable_preimage ρ f hf U.1 g)
  refine Descent.existsUnique_desc (localLabel ρ f hf U.1) σ
    (CurveSpec.chartSheet_deck ρ f hf U.1) (localLabel_appTop_lift ρ f hf U.1)
    (fun j => (f ⁻¹ᵁ U.1).ι ≫ k j) ?_ (localLabel_appTop_ext ρ f hf U.1)
    (localLabel_jointly_surjective ρ f hf U) ?_ ?_
  · intro g j
    dsimp only [σ]
    rw [Scheme.Hom.resLE_comp_ι_assoc, hk]
  · intro j
    have := localLabel_integral ρ f hf U j
    exact (localLabel ρ f hf U.1 j).isClosedMap
  · intro i j y z e
    have h := (label_local ρ f hf U y i).trans
      ((congrArg (chart ρ f hf I U) e).trans (label_local ρ f hf U z j).symm)
    obtain ⟨g, hg, rfl⟩ := (label_eq ρ f hf y.val z.val i j).mp h
    change k (g • j) y.val = k j z.val
    rw [← hg]
    exact congrArg (fun t : Y ⟶ Z => t z.val) (hk g j)

end Liu1912.CurveQuotient
