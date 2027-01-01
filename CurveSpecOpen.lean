module

public import CurveSpecStalk

/-! Morphisms from an affine open to an affine scheme and the induced
pullback into a completed stalk of the ambient scheme. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveSpec
open AlgebraicGeometry CategoryTheory CurveScheme IsLocalRing AdicCompletion

section
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

theorem local_le (e : R ≃+* S) :
    maximalIdeal R ≤ (maximalIdeal S).comap e.toRingHom :=
  Ideal.map_le_iff_le_comap.mp (map_ringEquiv_maximalIdeal e).le

theorem local_leftInverse (e : R ≃+* S) :
    Function.LeftInverse (FormalMap.pull e.symm.toRingHom (local_le e.symm))
      (FormalMap.pull e.toRingHom (local_le e)) := by
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective _ _ a
  apply ext_evalₐ
  intro n
  rw [FormalMap.pull_eval, FormalMap.pull_eval, evalₐ_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (e.symm_apply_apply (x.val n))

def localEquiv (e : R ≃+* S) :
    AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal S) S :=
  RingEquiv.ofBijective (FormalMap.pull e.toRingHom (local_le e))
    ⟨(local_leftInverse e).injective, (local_leftInverse e.symm).surjective⟩
end

variable {Y : Scheme.{0}} {V : Y.Opens} (y : V) {A : Type} [CommRing A]
  (φ : A →+* Γ(Y, V)) {p : Ideal A}

/-- A map into Spec A defined by sections on V. -/
def fromOpen : V.toScheme ⟶ space A :=
  V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

theorem fromOpen_app :
    (Scheme.ΓSpecIso (.of A)).inv ≫ (fromOpen φ).appTop =
      CommRingCat.ofHom φ ≫ V.topIso.inv := by
  rw [fromOpen, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]

theorem fromOpen_point (hV : IsAffineOpen V) :
    fromOpen φ y = point ((hV.primeIdealOf y).asIdeal.comap φ) := rfl

theorem top_germ :
    V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ y trivial ≫ (V.stalkIso y).hom =
      Y.presheaf.germ V y.val y.property := by
  refine (congrArg (fun l => V.topIso.inv ≫ l)
    (V.germ_stalkIso_hom (V := ⊤) y trivial)).trans ?_
  exact Y.presheaf.germ_res (eqToHom V.ι_image_top) y.val ⟨y, trivial, rfl⟩

theorem fromOpen_germ [p.IsPrime] (h : fromOpen φ y = point p) (a : A) :
    (V.stalkIso y).hom (pointPull (fromOpen φ) h (germ p a)) =
      Y.presheaf.germ V y.val y.property (φ a) := by
  change (V.stalkIso y).hom (pointPull (fromOpen φ) h
    ((space A).presheaf.germ ⊤ (point p) trivial ((Scheme.ΓSpecIso (.of A)).inv a))) = _
  rw [pointPull_germ (fromOpen φ) h (U := ⊤) (V := ⊤) (by simp) trivial trivial]
  have e : (fromOpen φ).appLE ⊤ ⊤ (by simp) = (fromOpen φ).appTop :=
    (fromOpen φ).appLE_eq_app
  rw [e, ← CommRingCat.comp_apply (Scheme.ΓSpecIso (.of A)).inv, fromOpen_app,
    CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    top_germ y]
  rfl

def completedIso {S T : Scheme.{0}} {s : S} {t : T}
    (e : S.presheaf.stalk s ≅ T.presheaf.stalk t) : completedAt s ≃+* completedAt t :=
  localEquiv e.commRingCatIsoToRingEquiv

def toAmbient : completedAt (X := V.toScheme) y ≃+* completedAt y.val :=
  completedIso (S := V.toScheme) (s := y) (T := Y) (t := y.val) (V.stalkIso y)

theorem fromOpen_square [p.IsMaximal] (hV : IsAffineOpen V)
    [(hV.primeIdealOf y).asIdeal.IsMaximal] (h : fromOpen φ y = point p)
    (le : p ≤ (hV.primeIdealOf y).asIdeal.comap φ) :
    (toAmbient y).toRingHom.comp
      ((completedPull (fromOpen φ) h).comp (completed p).toRingHom) =
    (sectionToStalk hV y).toRingHom.comp (FormalMap.pull φ le) := by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf y
  have := hV.isLocalization_stalk y
  have : IsLocalRing (V.toScheme.presheaf.stalk y) := V.toScheme.toLocallyRingedSpace.isLocalRing y
  apply RingHom.ext
  intro a
  obtain ⟨z, rfl⟩ := mk_surjective _ _ a
  apply ext_evalₐ
  intro n
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  change evalₐ _ n (FormalMap.pull _
    (local_le (V.stalkIso y).commRingCatIsoToRingEquiv)
    (completedPull (fromOpen φ) h (FormalMap.pull _ (germ_le p) _))) =
    evalₐ _ n (FormalMap.pull _ (localization_le _ (Y.presheaf.stalk y))
      (FormalMap.pull φ le _))
  unfold completedPull
  rw [FormalMap.pull_eval, FormalMap.pull_eval, FormalMap.pull_eval,
    FormalMap.pull_eval, FormalMap.pull_eval, evalₐ_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (fromOpen_germ y φ h (z.val n))

end Liu1912.CurveSpec
