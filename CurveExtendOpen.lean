module

public import CurveExtend
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Extend an action given only on the preimage of a nonempty open.
No action on the ramified locus or on the function field is required. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)

omit [AlgebraicGeometry.IsIntegral X] in
theorem deck_ext_open (U : X.Opens) [Nonempty U] {j k : Aut Y}
    (hj : j.asIso.hom ≫ f = f) (hk : k.asIso.hom ≫ f = f)
    (e : (f ⁻¹ᵁ U).ι ≫ j.asIso.hom = (f ⁻¹ᵁ U).ι ≫ k.asIso.hom) : j = k := by
  have : IsDominant (f ⁻¹ᵁ U).ι := Opens.isDominant_ι
    ((f ⁻¹ᵁ U).isOpen.dense (by simpa using nonempty_preimage f U))
  exact Aut.ext (Iso.ext (ext_of_isDominant_of_isSeparated f (hj.trans hk.symm) _ e))

include hn hU in
theorem existsUnique_extendAut_affine (j : Aut (f ⁻¹ᵁ U).toScheme)
    (hj : j.asIso.hom ≫ (f ∣_ U) = f ∣_ U) :
    ∃! k : Aut Y, k.asIso.hom ≫ f = f ∧
      (f ⁻¹ᵁ U).ι ≫ k.asIso.hom = j.asIso.hom ≫ (f ⁻¹ᵁ U).ι := by
  have hV := hU.preimage f
  have := nonempty_preimage f U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen Y _ hV
  let e := hV.isoSpec.symm ≪≫ j.asIso ≪≫ hV.isoSpec
  let φ : Γ(Y, f ⁻¹ᵁ U) ≅ Γ(Y, f ⁻¹ᵁ U) := {
    hom := Spec.preimage e.hom
    inv := Spec.preimage e.inv
    hom_inv_id := by rw [← Spec.preimage_comp, e.inv_hom_id, Spec.preimage_id]
    inv_hom_id := by rw [← Spec.preimage_comp, e.hom_inv_id, Spec.preimage_id]
  }
  have hφ : Spec.map φ.hom ≫ hV.fromSpec =
      hV.isoSpec.inv ≫ j.asIso.hom ≫ (f ⁻¹ᵁ U).ι := by
    change Spec.map (Spec.preimage e.hom) ≫ _ = _
    rw [Spec.map_preimage]
    dsimp only [e, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, hV.isoSpec_hom_fromSpec]
  have hbase : f.app U ≫ φ.hom = f.app U := by
    have he := IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl
    rw [Scheme.Hom.appLE_eq_app] at he
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, Spec.map_comp_assoc, he, ← Category.assoc, hφ,
      Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc j.asIso.hom,
      hj, morphismRestrict_ι]
    rfl
  let σ : Y.functionField ≃+* Y.functionField :=
    IsFractionRing.ringEquivOfRingEquiv φ.commRingCatIsoToRingEquiv
  have hs (a : Γ(Y, f ⁻¹ᵁ U)) :
      σ (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField a) =
        algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField (φ.hom a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap φ.commRingCatIsoToRingEquiv a
  have fix : σ.toRingHom.comp (genericPull f) = genericPull f := by
    apply IsFractionRing.ringHom_ext (A := Γ(X, U))
    intro a
    rw [RingHom.comp_apply, genericPull_apply f (U := U) (V := f ⁻¹ᵁ U) le_rfl,
      Scheme.Hom.appLE_eq_app]
    exact (hs _).trans (congrArg (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField)
      (congrArg (fun l : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ U) => l a) hbase))
  have hf : ∀ x, σ (genericPull f x) = genericPull f x := DFunLike.congr_fun fix
  have hk : (f ⁻¹ᵁ U).ι ≫ (extendAut f hn σ hf).asIso.hom = j.asIso.hom ≫ (f ⁻¹ᵁ U).ι := by
    have eq := Extend.eq_sectionPull f hn σ.toRingHom hf hU φ.hom (fun a => (hs a).symm)
    change (f ⁻¹ᵁ U).ι ≫ Extend.extend f hn σ.toRingHom hf = _
    rw [Extend.ι_extend f hn _ hf hU, ← eq, hφ, ← hV.isoSpec_hom, Iso.hom_inv_id_assoc]
  exact ⟨extendAut f hn σ hf, ⟨extendAut_over f hn σ hf, hk⟩, fun l hl =>
    deck_ext_open f U hl.1 (extendAut_over f hn σ hf) (hl.2.trans hk.symm)⟩

include hn in
theorem existsUnique_extendAut_open (j : Aut (f ⁻¹ᵁ U).toScheme)
    (hj : j.asIso.hom ≫ (f ∣_ U) = f ∣_ U) :
    ∃! k : Aut Y, k.asIso.hom ≫ f = f ∧
      (f ⁻¹ᵁ U).ι ≫ k.asIso.hom = j.asIso.hom ≫ (f ⁻¹ᵁ U).ι := by
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  obtain ⟨V, hV, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (U := U) (x := x.val) x.property
  have : Nonempty V := ⟨⟨_, hx⟩⟩
  let i := Y.homOfLE (f.preimage_mono hle)
  have ei : i ≫ (f ⁻¹ᵁ U).ι = (f ⁻¹ᵁ V).ι := Scheme.homOfLE_ι _ _
  have ed : IsDominant i := Opens.isDominant_homOfLE
    ((f ⁻¹ᵁ V).isOpen.dense (by simpa using nonempty_preimage f V)) _
  have hj' : j.asIso.hom ≫ (f ⁻¹ᵁ U).ι ≫ f = (f ⁻¹ᵁ U).ι ≫ f := by
    rw [← morphismRestrict_ι, ← Category.assoc, hj]
  have hjinv : j.asIso.inv ≫ (f ⁻¹ᵁ U).ι ≫ f = (f ⁻¹ᵁ U).ι ≫ f := by
    rw [← cancel_epi j.asIso.hom, j.asIso.hom_inv_id_assoc, hj']
  have restrict (l : (f ⁻¹ᵁ U).toScheme ⟶ (f ⁻¹ᵁ U).toScheme)
      (hl : l ≫ (f ⁻¹ᵁ U).ι ≫ f = (f ⁻¹ᵁ U).ι ≫ f) :
      ∃ l' : (f ⁻¹ᵁ V).toScheme ⟶ (f ⁻¹ᵁ V).toScheme, l' ≫ i = i ≫ l := by
    have e : (i ≫ l ≫ (f ⁻¹ᵁ U).ι) ≫ f = (f ⁻¹ᵁ V).ι ≫ f := by
      rw [Category.assoc, Category.assoc, hl, ← Category.assoc, ei]
    have im : Set.range (i ≫ l ≫ (f ⁻¹ᵁ U).ι) ⊆ Set.range (f ⁻¹ᵁ V).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨a, rfl⟩
      change f ((i ≫ l ≫ (f ⁻¹ᵁ U).ι) a) ∈ V
      rw [← Scheme.Hom.comp_apply, e]
      exact a.property
    refine ⟨IsOpenImmersion.lift _ _ im, ?_⟩
    rw [← cancel_mono (f ⁻¹ᵁ U).ι, Category.assoc, ei,
      IsOpenImmersion.lift_fac, Category.assoc]
  obtain ⟨k, hk⟩ := restrict _ hj'
  obtain ⟨k', hk'⟩ := restrict _ hjinv
  let a : Aut (f ⁻¹ᵁ V).toScheme := .of {
    hom := k
    inv := k'
    hom_inv_id := by
      rw [← cancel_mono i, Category.assoc, hk', ← Category.assoc, hk, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      rw [← cancel_mono i, Category.assoc, hk, ← Category.assoc, hk', Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  have ha : a.asIso.hom ≫ (f ∣_ V) = f ∣_ V := by
    change k ≫ _ = _
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← ei,
      Category.assoc, ← Category.assoc k, hk, Category.assoc, hj']
  obtain ⟨b, ⟨hb, he⟩, _⟩ := existsUnique_extendAut_affine f hn hV a ha
  have h : (f ⁻¹ᵁ U).ι ≫ b.asIso.hom = j.asIso.hom ≫ (f ⁻¹ᵁ U).ι := by
    apply ext_of_isDominant_of_isSeparated f _ i
    · rw [← Category.assoc, ei, he]
      change k ≫ _ = _
      rw [← ei, ← Category.assoc, hk, Category.assoc]
    · rw [Category.assoc, Category.assoc, hb, hj']
  exact ⟨b, ⟨hb, h⟩, fun c hc => deck_ext_open f U hc.1 hb (hc.2.trans h.symm)⟩

variable {G : Type} [Group G] (τ : G →* Aut (f ⁻¹ᵁ U).toScheme)
  (hτ : ∀ g, (τ g).asIso.hom ≫ (f ∣_ U) = f ∣_ U)

include hn hτ in
theorem existsUnique_extendDeck_open :
    ∃! ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      ∀ g, (f ⁻¹ᵁ U).ι ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ (f ⁻¹ᵁ U).ι := by
  choose j hj using fun g => (existsUnique_extendAut_open f hn (τ g) (hτ g)).exists
  let ρ : G →* Aut Y := {
    toFun := j
    map_one' := by
      apply deck_ext_open f U (hj 1).1 (Category.id_comp _)
      rw [(hj 1).2, map_one]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    map_mul' g k := by
      apply deck_ext_open f U (hj (g * k)).1
      · rw [Aut.mul_asIso, Iso.trans_hom, Category.assoc, (hj g).1, (hj k).1]
      · rw [(hj (g * k)).2, map_mul, Aut.mul_asIso, Iso.trans_hom, Aut.mul_asIso,
          Iso.trans_hom, ← Category.assoc (f ⁻¹ᵁ U).ι, (hj k).2, Category.assoc,
          Category.assoc, (hj g).2]
  }
  refine ⟨ρ, ⟨fun g => (hj g).1, fun g => (hj g).2⟩, fun μ hμ => ?_⟩
  exact MonoidHom.ext fun g => deck_ext_open f U (hμ.1 g) (hj g).1
    ((hμ.2 g).trans (hj g).2.symm)

include hn hτ in
/-- The simple transitivity test for the restricted cover is inherited
by the extended action on the same fibres of the original cover. -/
theorem exists_deck_of_open_orbit
    (tor : ∀ y : f ⁻¹ᵁ U, IsClosed {(f ∣_ U) y} →
      ∀ z : f ⁻¹ᵁ U, (f ∣_ U) z = (f ∣_ U) y → ∃! g, (τ g).asIso.hom y = z) :
    ∃ ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g, (f ⁻¹ᵁ U).ι ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ (f ⁻¹ᵁ U).ι) ∧
      ∀ y : Y, f y ∈ U → IsClosed {f y} →
        ∀ z : Y, f z = f y → ∃! g, (ρ g).asIso.hom y = z := by
  obtain ⟨ρ, ⟨hf, he⟩, _⟩ := existsUnique_extendDeck_open f hn τ hτ
  refine ⟨ρ, hf, he, fun y hy hc z hz => ?_⟩
  let y' : f ⁻¹ᵁ U := ⟨y, hy⟩
  let z' : f ⁻¹ᵁ U := ⟨z, show f z ∈ U by rw [hz]; exact hy⟩
  have hclosed : IsClosed {(f ∣_ U) y'} := by
    have eq : U.ι ⁻¹' {f y} = {(f ∣_ U) y'} := by
      ext x
      change x.val = f y ↔ x = (f ∣_ U) y'
      have e := morphismRestrict_base_coe f U y'
      exact ⟨fun h => Subtype.ext (h.trans e.symm), fun h => (congrArg Subtype.val h).trans e⟩
    rw [← eq]
    exact hc.preimage U.ι.continuous
  have hzy : (f ∣_ U) z' = (f ∣_ U) y' := by
    exact Subtype.ext ((morphismRestrict_base_coe f U z').trans
      (hz.trans (morphismRestrict_base_coe f U y').symm))
  have e (g : G) : (ρ g).asIso.hom y = ((τ g).asIso.hom y').val :=
    congrArg (fun l : (f ⁻¹ᵁ U).toScheme ⟶ Y => l y') (he g)
  obtain ⟨g, hg, unique⟩ := tor y' hclosed z' hzy
  exact ⟨g, (e g).trans (congrArg Subtype.val hg), fun k hk =>
    unique k (Subtype.ext ((e k).symm.trans hk))⟩

end Liu1912.CurveScheme
