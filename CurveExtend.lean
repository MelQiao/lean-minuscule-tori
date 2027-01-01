module

public import CurveExtendMap

/-! Liu v3, Construction 19.3(1). A finite normal integral cover carries
the unique deck action inducing a given action over the base function field. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (σ : Y.functionField ≃+* Y.functionField)
  (hs : ∀ x, σ (genericPull f x) = genericPull f x)

/-- Extend a field automorphism as the pullback of a scheme automorphism. -/
def extendAut : Aut Y :=
  let ht : ∀ x, σ.symm (genericPull f x) = genericPull f x :=
    fun x => σ.symm_apply_eq.mpr (hs x).symm
  .of {
    hom := Extend.extend f hn σ.toRingHom hs
    inv := Extend.extend f hn σ.symm.toRingHom ht
    hom_inv_id := Extend.extend_comp_id f hn _ hs _ ht σ.apply_symm_apply
    inv_hom_id := Extend.extend_comp_id f hn _ ht _ hs σ.symm_apply_apply
  }

theorem extendAut_over : (extendAut f hn σ hs).asIso.hom ≫ f = f :=
  Extend.extend_over f hn σ.toRingHom hs

theorem genericPull_extendAut : genericPull (extendAut f hn σ hs).asIso.hom = σ.toRingHom :=
  Extend.genericPull_of_eq_extend f hn σ.toRingHom hs _ rfl

theorem eq_extendAut (j : Aut Y) (e : j.asIso.hom ≫ f = f)
    (hj : genericPull j.asIso.hom = σ.toRingHom) : j = extendAut f hn σ hs :=
  Aut.ext (Iso.ext (Extend.eq_extend f hn σ.toRingHom hs j.asIso.hom e hj))

include hn hs in
theorem existsUnique_extendAut :
    ∃! j : Aut Y, j.asIso.hom ≫ f = f ∧ genericPull j.asIso.hom = σ.toRingHom :=
  ⟨extendAut f hn σ hs, ⟨extendAut_over f hn σ hs, genericPull_extendAut f hn σ hs⟩,
    fun j hj => eq_extendAut f hn σ hs j hj.1 hj.2⟩

variable {G : Type} [Group G] [MulSemiringAction G Y.functionField]
  (hfix : ∀ (g : G) x, g • genericPull f x = genericPull f x)

/-- The action on functions is pullback by the inverse deck transformation. -/
def extendDeck : G →* Aut Y where
  toFun g := extendAut f hn (MulSemiringAction.toRingEquiv G Y.functionField g⁻¹) (hfix g⁻¹)
  map_one' := by
    symm
    apply eq_extendAut
    · exact Category.id_comp _
    · change genericPull (𝟙 Y) = _
      rw [genericPull_one]
      ext a
      change a = (1 : G)⁻¹ • a
      rw [inv_one, one_smul]
  map_mul' g k := by
    symm
    apply eq_extendAut
    · rw [Aut.mul_asIso, Iso.trans_hom, Category.assoc]
      exact (congrArg (_ ≫ ·) (extendAut_over f hn _ (hfix g⁻¹))).trans
        (extendAut_over f hn _ (hfix k⁻¹))
    · let j (a : G) :=
        extendAut f hn (MulSemiringAction.toRingEquiv G Y.functionField a⁻¹) (hfix a⁻¹)
      have e (a : G) : genericPull (j a).asIso.hom =
          (MulSemiringAction.toRingEquiv G Y.functionField a⁻¹).toRingHom :=
        genericPull_extendAut f hn _ (hfix a⁻¹)
      change genericPull ((j k).asIso.hom ≫ (j g).asIso.hom) = _
      rw [genericPull_comp, e, e]
      ext a
      change k⁻¹ • g⁻¹ • a = (g * k)⁻¹ • a
      rw [mul_inv_rev, mul_smul]

theorem extendDeck_over (g : G) : (extendDeck f hn hfix g).asIso.hom ≫ f = f :=
  extendAut_over f hn _ (hfix g⁻¹)

theorem genericPull_extendDeck (g : G) (a : Y.functionField) :
    genericPull (extendDeck f hn hfix g).asIso.inv a = g • a := by
  change genericPull ((extendDeck f hn hfix g)⁻¹).asIso.hom a = _
  rw [← map_inv]
  have e := genericPull_extendAut f hn
    (MulSemiringAction.toRingEquiv G Y.functionField (g⁻¹)⁻¹) (hfix (g⁻¹)⁻¹)
  exact (DFunLike.congr_fun e a).trans (by change (g⁻¹)⁻¹ • a = _; rw [inv_inv])

theorem eq_extendDeck (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (he : ∀ g a, genericPull (ρ g).asIso.inv a = g • a) :
    ρ = extendDeck f hn hfix := by
  apply MonoidHom.ext
  intro g
  apply eq_extendAut f hn _ (hfix g⁻¹) _ (hf g)
  apply RingHom.ext
  intro a
  have e := he g⁻¹ a
  rw [map_inv] at e
  exact e

include hn hfix in
theorem existsUnique_extendDeck :
    ∃! ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      ∀ g a, genericPull (ρ g).asIso.inv a = g • a :=
  ⟨extendDeck f hn hfix, ⟨extendDeck_over f hn hfix, genericPull_extendDeck f hn hfix⟩,
    fun ρ h => eq_extendDeck f hn hfix ρ h.1 h.2⟩

include hn in
theorem exists_deck_of_generic_galois
    (hG : letI := (genericPull f).toAlgebra
          IsGaloisGroup G X.functionField Y.functionField) :
    ∃ ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g a, genericPull (ρ g).asIso.inv a = g • a) ∧
      (letI := (genericPull f).toAlgebra
       letI := fieldAction ρ
       IsGaloisGroup G X.functionField Y.functionField) := by
  let _ := (genericPull f).toAlgebra
  have h : IsGaloisGroup G X.functionField Y.functionField := hG
  have : SMulCommClass G X.functionField Y.functionField := h.commutes
  have fix : ∀ (g : G) x, g • genericPull f x = genericPull f x :=
    fun g x => smul_algebraMap (A := Y.functionField) g x
  refine ⟨extendDeck f hn fix, extendDeck_over f hn fix, genericPull_extendDeck f hn fix, ?_⟩
  exact @IsGaloisGroup.of_mulEquiv G X.functionField Y.functionField _ _ _ _ _ h G _
    (fieldAction (extendDeck f hn fix)) (MulEquiv.refl G)
    fun g a => (genericPull_extendDeck f hn fix g a).symm

end Liu1912.CurveScheme
