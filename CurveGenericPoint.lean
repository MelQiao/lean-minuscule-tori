module

public import CurveLaurentMap
public import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! The punctured disc is a scheme-valued point of the regular open,
even at a branch of the covering. Compare its generic and closed images.
No centralizer at a branch point is identified with a split torus. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveSpec CurveGlobal Quadratic

variable {X Y : Scheme.{0}} {x : X} {y : Y}

/-- The map from the spectrum of the completed stalk in a prescribed chart. -/
def formalDisc (d : completedAt x ≃+* O) : space O ⟶ X :=
  Spec.map (CommRingCat.ofHom (d.toRingHom.comp
    (algebraMap (X.presheaf.stalk x) (completedAt x)))) ≫ X.fromSpecStalk x

def puncturedDisc (d : completedAt x ≃+* O) : space L ⟶ X :=
  Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ)) ≫ formalDisc d

set_option backward.isDefEq.respectTransparency false in
theorem formalDisc_closed [IsLocallyNoetherian X] (d : completedAt x ≃+* O) :
    formalDisc d (IsLocalRing.closedPoint O) = x := by
  have : IsLocalHom d.toRingHom := isLocalHom_toRingHom d
  have := RingHom.isLocalHom_comp d.toRingHom
    (algebraMap (X.presheaf.stalk x) (completedAt x))
  rw [formalDisc, Scheme.Hom.comp_apply, Spec_closedPoint]
  exact Scheme.fromSpecStalk_closedPoint

theorem formalDisc_map (f : Y ⟶ X) (h : f y = x)
    (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O)
    (r : O →+* O) (he : ∀ a, dc (completedPull f h a) = r (d a)) :
    formalDisc dc ≫ f = Spec.map (CommRingCat.ofHom r) ≫ formalDisc d := by
  subst x
  let a := d.toRingHom.comp (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y)))
  let b := dc.toRingHom.comp (algebraMap (Y.presheaf.stalk y) (completedAt y))
  have hh : f.stalkMap y ≫ CommRingCat.ofHom b =
      CommRingCat.ofHom a ≫ CommRingCat.ofHom r := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    have hz := he (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y)) z)
    rw [completedPull_rfl, stalkPull, FormalMap.pull_affine] at hz
    exact hz
  rw [formalDisc, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, formalDisc,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  exact congrArg (fun c => Spec.map c ≫ X.fromSpecStalk (f y)) hh

theorem puncturedDisc_map (f : Y ⟶ X) (h : f y = x)
    (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O)
    (r : O →+* O) (he : ∀ a, dc (completedPull f h a) = r (d a))
    (τ : L →+* L) (hτ : ∀ a : O, (r a : L) = τ (a : L)) :
    puncturedDisc dc ≫ f = Spec.map (CommRingCat.ofHom τ) ≫ puncturedDisc d := by
  have eq : CommRingCat.ofHom r ≫ CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ) =
      CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ) ≫ CommRingCat.ofHom τ :=
    CommRingCat.hom_ext (RingHom.ext hτ)
  rw [puncturedDisc, Category.assoc, formalDisc_map f h d dc r he, puncturedDisc,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, eq]

section
variable [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] (d : completedAt x ≃+* O)

set_option backward.isDefEq.respectTransparency false in
theorem puncturedDisc_generic :
    puncturedDisc d =
      Spec.map (CommRingCat.ofHom (expansion d)) ≫ X.fromSpecStalk (genericPoint X) := by
  have eq : CommRingCat.ofHom (d.toRingHom.comp
      (algebraMap (X.presheaf.stalk x) (completedAt x))) ≫
      CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ) =
      X.presheaf.stalkSpecializes (genericPoint_specializes x) ≫ CommRingCat.ofHom (expansion d) :=
    CommRingCat.hom_ext (RingHom.ext fun a => (expansion_stalk d a).symm)
  rw [puncturedDisc, formalDisc, ← Spec.map_comp_assoc, eq, Spec.map_comp_assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem puncturedDisc_apply (z : space L) : puncturedDisc d z = genericPoint X := by
  rw [puncturedDisc_generic, Scheme.Hom.comp_apply]
  exact (congrArg (X.fromSpecStalk (genericPoint X))
    (Subsingleton.elim _ (IsLocalRing.closedPoint X.functionField))).trans
    Scheme.fromSpecStalk_closedPoint

theorem puncturedDisc_lift (i : Y ⟶ X) [IsOpenImmersion i] [Nonempty Y] :
    ∃! j : space L ⟶ Y, j ≫ i = puncturedDisc d := by
  have h : Set.range (puncturedDisc d) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    rw [puncturedDisc_apply]
    exact ((genericPoint_spec X).mem_open_set_iff i.isOpenEmbedding.isOpen_range).mpr
      (by simpa using Set.range_nonempty i)
  exact ⟨IsOpenImmersion.lift i _ h, IsOpenImmersion.lift_fac _ _ _,
    fun j hj => (cancel_mono i).mp (hj.trans (IsOpenImmersion.lift_fac _ _ _).symm)⟩

end

/-- Compatibility with the specified structure map, as a morphism of schemes. -/
theorem ComplexDisc.formal_over {π : X ⟶ Spec (.of ℂ)}
    {d : completedAt x ≃+* O} (h : ComplexDisc π x d) :
    formalDisc d ≫ π = Spec.map (CommRingCat.ofHom (PowerSeries.C : ℂ →+* O)) := by
  rw [formalDisc, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    Spec.fromSpecStalk_eq, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  have hz := h z
  rw [germConstant, pointPull_self] at hz
  exact hz

theorem ComplexDisc.punctured_over {π : X ⟶ Spec (.of ℂ)}
    {d : completedAt x ≃+* O} (h : ComplexDisc π x d) :
    puncturedDisc d ≫ π =
      Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C)) := by
  rw [puncturedDisc, Category.assoc, h.formal_over, ← Spec.map_comp]
  rfl

/-- The closed point obstructs the same lifting statement on the full disc. -/
theorem formalDisc_excluded [IsLocallyNoetherian X] (d : completedAt x ≃+* O)
    (i : Y ⟶ X) (hx : x ∉ Set.range i) (j : space O ⟶ Y) :
    j ≫ i ≠ formalDisc d := by
  intro h
  exact hx ⟨j (IsLocalRing.closedPoint O),
    (congrArg (fun f : space O ⟶ X => f (IsLocalRing.closedPoint O)) h).trans
      (formalDisc_closed d)⟩

end Liu1912.CurveScheme
