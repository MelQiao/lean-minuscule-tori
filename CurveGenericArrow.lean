module

public import CurveFieldPoint
public import CurveOpenPoint

/-! A point of the generic fibre over the quadratic Laurent field, as
a scheme morphism and as an embedding of the actual function field. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveSpec CurveGlobal Quadratic

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

def fieldPoint (b : X.functionField →+* L) : space L ⟶ X :=
  Spec.map (CommRingCat.ofHom b) ≫ X.fromSpecStalk (genericPoint X)

theorem fieldPoint_injective : Function.Injective (fieldPoint (X := X)) := by
  intro a b he
  let D (g : X.functionField →+* L) :
      Σ x, { f : X.presheaf.stalk x ⟶ CommRingCat.of L // IsLocalHom f.hom } :=
    ⟨genericPoint X, CommRingCat.ofHom g, by
      constructor
      intro z hz
      exact isUnit_iff_ne_zero.mpr (fun h => hz.ne_zero (by rw [h, map_zero]))⟩
  have h : D a = D b := (SpecToEquivOfLocalRing X (.of L)).symm.injective he
  exact congrArg CommRingCat.Hom.hom (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2))

theorem fieldPoint_of_generic (j : space L ⟶ X)
    (hj : j (IsLocalRing.closedPoint L) = genericPoint X) :
    ∃! b : X.functionField →+* L, fieldPoint b = j := by
  let a := (SpecToEquivOfLocalRing X (.of L)) j
  have hu : (SpecToEquivOfLocalRing X (.of L)).symm a = j := Equiv.symm_apply_apply _ _
  have hx : a.1 = genericPoint X := hj
  obtain ⟨x, g, _⟩ := a
  change x = genericPoint X at hx
  subst x
  exact ⟨g.hom, hu, fun b hb => fieldPoint_injective (hb.trans hu.symm)⟩

theorem fieldPoint_pre (b : X.functionField →+* L) (a : L →+* L) :
    Spec.map (CommRingCat.ofHom a) ≫ fieldPoint b = fieldPoint (a.comp b) := by
  unfold fieldPoint
  rw [← Spec.map_comp_assoc]
  rfl

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] in
theorem stalk_spec (f : Y ⟶ X) {x : X} {y : Y} (h : f y = x) :
    Spec.map (CommRingCat.ofHom (pointPull f h)) ≫ X.fromSpecStalk x =
      Y.fromSpecStalk y ≫ f := by
  subst x
  rw [pointPull_self]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk f

set_option backward.isDefEq.respectTransparency false in
theorem fieldPoint_post (b : Y.functionField →+* L) (f : Y ⟶ X)
    [AlgebraicGeometry.Surjective f] : fieldPoint b ≫ f = fieldPoint (b.comp (genericPull f)) := by
  rw [fieldPoint, Category.assoc, ← stalk_spec f (generic_image f), ← Spec.map_comp_assoc]
  rfl

variable [IsLocallyNoetherian X] (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    {G : Type} [Group G] (ρ : G →* Aut Y) (x : X) (d : completedAt x ≃+* O)
    (b : Y.functionField →+* L) (s : G)

theorem quadraticPoint_iff_arrows :
    QuadraticPoint f ρ x d b s ↔
      fieldPoint b ≫ f = CurveSpec.base K L ≫ basePoint d ∧
      fieldPoint b ≫ (ρ s).asIso.hom = conjugation ≫ fieldPoint b := by
  have h : puncturedDisc d = fieldPoint (expansion d) := puncturedDisc_generic _
  rw [fieldPoint_post, fieldPoint_post, basePoint_pull, h, fieldPoint_pre, conjugation,
    fieldPoint_pre, fieldPoint_injective.eq_iff, fieldPoint_injective.eq_iff]
  exact and_congr ⟨fun he => RingHom.ext he, fun e z => DFunLike.congr_fun e z⟩
    ⟨fun he => RingHom.ext he, fun e z => DFunLike.congr_fun e z⟩

end Liu1912.CurveScheme
