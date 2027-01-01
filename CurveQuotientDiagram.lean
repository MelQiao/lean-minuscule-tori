module

public import CurveSpecCover
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! The invariant algebra of the labelled cover over an open of the base,
including its actual restriction morphisms. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme Fibre.Affine
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (I : Type) [MulAction G I]

abbrev ring (U : X.Opens) : CommRingCat :=
  letI := (f.app U).hom.toAlgebra
  letI := deckAction ρ (stable_preimage ρ f hf U)
  letI := deck_scalar ρ f hf U
  .of (invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I)

def res {V U : X.Opens} (i : V ≤ U) : Γ(Y, f ⁻¹ᵁ U) →+* Γ(Y, f ⁻¹ᵁ V) :=
  (Y.presheaf.map (homOfLE (f.preimage_mono i)).op).hom

theorem deck_res {V U : X.Opens} (i : V ≤ U) (g : G) :
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deckAction ρ (stable_preimage ρ f hf V)
    ∀ a : Γ(Y, f ⁻¹ᵁ U), res f i (g • a) = g • res f i a := by
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  let _ := deckAction ρ (stable_preimage ρ f hf V)
  have eq : (res f i).comp (deckMap ρ (stable_preimage ρ f hf U) g⁻¹) =
      (deckMap ρ (stable_preimage ρ f hf V) g⁻¹).comp (res f i) := by
    unfold res deckMap
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.appLE_map,
      Scheme.Hom.map_appLE]
  exact DFunLike.congr_fun eq

def restrict {V U : X.Opens} (i : V ≤ U) : ring ρ f hf I U →+* ring ρ f hf I V := by
  let _ := (f.app U).hom.toAlgebra
  let _ := (f.app V).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  let _ := deckAction ρ (stable_preimage ρ f hf V)
  have := deck_scalar ρ f hf U
  have := deck_scalar ρ f hf V
  let R : (I → Γ(Y, f ⁻¹ᵁ U)) →+* (I → Γ(Y, f ⁻¹ᵁ V)) :=
    RingHom.pi fun j => (res f i).comp (Pi.evalRingHom _ j)
  refine R.restrict (invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I)
    (invariant G Γ(X, V) Γ(Y, f ⁻¹ᵁ V) I) ?_
  intro a ha g
  funext j
  change g • res f i (a (g⁻¹ • j)) = res f i (a j)
  rw [← deck_res ρ f hf i]
  exact congrArg (res f i) (congrFun (ha g) j)

def diagram : X.Opensᵒᵖ ⥤ CommRingCat where
  obj U := ring ρ f hf I U.unop
  map i := CommRingCat.ofHom (restrict ρ f hf I i.unop.le)
  map_id U := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply Subtype.ext
    funext j
    change (Y.presheaf.map (𝟙 (.op (f ⁻¹ᵁ U.unop)))) (a.val j) = a.val j
    rw [Y.presheaf.map_id]
    rfl
  map_comp {U V W} i k := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply Subtype.ext
    funext j
    change (Y.presheaf.map ((homOfLE (f.preimage_mono i.unop.le)).op ≫
      (homOfLE (f.preimage_mono k.unop.le)).op)) (a.val j) = _
    rw [Y.presheaf.map_comp]
    rfl

def baseMap : X.presheaf ⟶ diagram ρ f hf I where
  app U :=
    letI := (f.app U.unop).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U.unop)
    letI := deck_scalar ρ f hf U.unop
    CommRingCat.ofHom (algebraMap Γ(X, U.unop) (invariant G Γ(X, U.unop) Γ(Y, f ⁻¹ᵁ U.unop) I))
  naturality {U V} i := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply Subtype.ext
    funext j
    exact congrArg (fun g : Γ(X, U.unop) ⟶ Γ(Y, f ⁻¹ᵁ V.unop) => g a) (f.naturality i)

set_option backward.isDefEq.respectTransparency false in
theorem res_away [IsAffineHom f] {U : X.Opens} (hU : IsAffineOpen U) (a : Γ(X, U)) :
    letI := (res f (X.basicOpen_le a)).toAlgebra
    IsLocalization.Away (f.app U a) Γ(Y, f ⁻¹ᵁ X.basicOpen a) := by
  let _ := (Y.presheaf.map (homOfLE (Y.basicOpen_le (f.app U a))).op).hom.toAlgebra
  unfold res
  rw! (castMode := .all) [f.preimage_basicOpen a]
  exact (hU.preimage f).isLocalization_basicOpen _

theorem res_projection {V U : X.Opens} (i : V ≤ U) (j : I) :
    letI := (f.app U).hom.toAlgebra
    letI := (f.app V).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deckAction ρ (stable_preimage ρ f hf V)
    letI := deck_scalar ρ f hf U
    letI := deck_scalar ρ f hf V
    (projection G j).toRingHom.comp (restrict ρ f hf I i) =
      (res f i).comp (projection G j).toRingHom := rfl

end Liu1912.CurveQuotient
