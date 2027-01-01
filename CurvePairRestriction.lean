module

public import CurvePairCoords

/-! Restrict to the regular locus only after gluing. Coordinates over
a chart meeting the boundary still restrict to sections. They give
an isomorphism whenever the entire chart lies in the regular locus. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits

variable {X Z : Scheme.{0}} {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    (D : Data O d) [IsAffineHom d] (cov : ∀ x : X, ∃ i, x ∈ O i) (U : X.Opens)

namespace Data

abbrev V := (D.proj cov ⁻¹ᵁ U).toScheme
abbrev inclusion : D.V cov U ⟶ D.total cov := (D.proj cov ⁻¹ᵁ U).ι
abbrev p : D.V cov U ⟶ U.toScheme := D.proj cov ∣_ U
abbrev q : D.V cov U ⟶ X := D.p cov U ≫ U.ι
abbrev toZ : D.V cov U ⟶ Z := D.inclusion cov U ≫ D.aux cov

theorem over : D.inclusion cov U ≫ D.proj cov = D.q cov U := (morphismRestrict_ι ..).symm

theorem toZ_base : D.toZ cov U ≫ d = D.q cov U := by
  rw [toZ, Category.assoc, D.aux_base, D.over]

theorem dom (S : X.Opens) :
    D.q cov U ⁻¹ᵁ S = D.inclusion cov U ⁻¹ᵁ D.proj cov ⁻¹ᵁ S := by
  rw [← Scheme.Hom.comp_preimage, D.over]

theorem domZ (S : X.Opens) :
    D.q cov U ⁻¹ᵁ S ≤ D.toZ cov U ⁻¹ᵁ d ⁻¹ᵁ S := by
  rw [← Scheme.Hom.comp_preimage, D.toZ_base]

def coeff (i : Chart O) : D.B i ⟶ Γ(D.V cov U, D.q cov U ⁻¹ᵁ i.S) :=
  D.coord cov i ≫ (D.inclusion cov U).appLE _ _ (D.dom cov U i.S).le

theorem aff_open (i : Chart O) (le : i.S ≤ U) :
    IsAffineOpen (D.q cov U ⁻¹ᵁ i.S) := by
  rw [D.dom]
  exact (D.aff cov i).preimage_of_isOpenImmersion _
    (by change _ ≤ (D.proj cov ⁻¹ᵁ U).ι.opensRange
        rw [Scheme.Opens.opensRange_ι]
        exact (D.proj cov).preimage_mono le)

theorem coeff_iso (i : Chart O) (le : i.S ≤ U) :
    IsIso (D.coeff cov U i) := by
  let r := D.inclusion cov U
  have hr : IsIso (r.app (D.proj cov ⁻¹ᵁ i.S)) := r.isIso_app _
    (by change _ ≤ (D.proj cov ⁻¹ᵁ U).ι.opensRange
        rw [Scheme.Opens.opensRange_ι]
        exact (D.proj cov).preimage_mono le)
  have iso (W : (D.V cov U).Opens) (e : W = r ⁻¹ᵁ (D.proj cov ⁻¹ᵁ i.S)) :
      IsIso (r.appLE _ W e.le) := by
    subst W
    rw [Scheme.Hom.appLE_eq_app]
    exact hr
  have := iso _ (D.dom cov U i.S)
  unfold coeff
  infer_instance

theorem coeff_res {i k : Chart O} (f : i ⟶ k) :
    D.r f ≫ D.coeff cov U i = D.coeff cov U k ≫
      (D.V cov U).presheaf.map (homOfLE ((D.q cov U).preimage_mono (Chart.sub f))).op := by
  rw [coeff, coeff, ← Category.assoc, D.coord_res,
    Category.assoc, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem coeff_aux (i : Chart O) :
    D.j i ≫ D.coeff cov U i = (D.toZ cov U).appLE _ _ (D.domZ cov U i.S) := by
  rw [coeff, ← Category.assoc, D.coord_aux, Scheme.Hom.appLE_comp_appLE]

end Data

namespace Deck
variable {D} {G : Type} [Group G] {σ : G →* Aut Z}
    {deck : ∀ g, (σ g).asIso.hom ≫ d = d} (A : Deck D σ deck)

def openEnd : G →* End (D.V cov U) where
  toFun g := .of ((A.action cov g).asIso.hom.resLE _ _ (stable _ (A.over cov) U g))
  map_one' := by
    apply CategoryTheory.End.ext
    rw [← cancel_mono (D.inclusion cov U)]
    change Scheme.Hom.resLE _ _ _ _ ≫ (D.proj cov ⁻¹ᵁ U).ι =
      𝟙 _ ≫ (D.proj cov ⁻¹ᵁ U).ι
    rw [Scheme.Hom.resLE_comp_ι, map_one, Category.id_comp]
    exact Category.comp_id _
  map_mul' g h := by
    apply CategoryTheory.End.ext
    rw [← cancel_mono (D.inclusion cov U)]
    change Scheme.Hom.resLE _ _ _ _ ≫ (D.proj cov ⁻¹ᵁ U).ι =
      (Scheme.Hom.resLE _ _ _ _ ≫ Scheme.Hom.resLE _ _ _ _) ≫ (D.proj cov ⁻¹ᵁ U).ι
    rw [Scheme.Hom.resLE_comp_resLE, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      map_mul, Aut.mul_asIso, Iso.trans_hom]

def τ : G →* Aut (D.V cov U) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (A.openEnd cov U).toHomUnits

theorem τ_inclusion (g : G) :
    (A.τ cov U g).asIso.hom ≫ D.inclusion cov U =
      D.inclusion cov U ≫ (A.action cov g).asIso.hom :=
  Scheme.Hom.resLE_comp_ι _ (stable _ (A.over cov) U g)

theorem τ_aux (g : G) :
    (A.τ cov U g).asIso.hom ≫ D.toZ cov U = D.toZ cov U ≫ (σ g).asIso.hom := by
  rw [Data.toZ, ← Category.assoc, A.τ_inclusion, Category.assoc, A.equivariant, Category.assoc]

theorem τ_base (g : G) :
    (A.τ cov U g).asIso.hom ≫ D.q cov U = D.q cov U := by
  rw [← D.toZ_base, ← Category.assoc, A.τ_aux, Category.assoc, deck]

theorem τ_over (g : G) :
    (A.τ cov U g).asIso.hom ≫ D.p cov U = D.p cov U := by
  rw [← cancel_mono U.ι, Category.assoc]
  exact A.τ_base cov U g

theorem coeff_action (i : Chart O) (g : G) :
    A.a i g ≫ D.coeff cov U i =
      D.coeff cov U i ≫ (A.τ cov U g).asIso.hom.appLE _ _
        (stable _ (A.τ_base cov U) i.S g) := by
  rw [Data.coeff, ← Category.assoc, A.coord_action, Category.assoc, Category.assoc,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact (show ∀ (f k : D.V cov U ⟶ D.total cov), f = k → ∀ a b,
    f.appLE (D.proj cov ⁻¹ᵁ i.S) (D.q cov U ⁻¹ᵁ i.S) a =
      k.appLE (D.proj cov ⁻¹ᵁ i.S) (D.q cov U ⁻¹ᵁ i.S) b from
    by rintro f _ rfl _ _; rfl) _ _ (A.τ_inclusion cov U g).symm _ _

end Deck
end Liu1912.Cartan.Based.PairGlue
