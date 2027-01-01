module

public import CurveOpenPoint
public import CurveTorsorGraph

/-! Rigidity of the lift to an auxiliary étale cover. Over a local
test ring, agreement on the closed subscheme forces the pair to
factor through the open diagonal. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Quadratic CurveSpec
open IsLocalRing

variable {X Z : Scheme.{0}} (p : Z ⟶ X) [Etale p]

theorem etale_rigid {R : Type} [CommRing R] [IsLocalRing R] {W : Scheme.{0}}
    (j : W ⟶ space R) (hj : closedPoint R ∈ Set.range j)
    {a b : space R ⟶ Z} (over : a ≫ p = b ≫ p) (agree : j ≫ a = j ≫ b) : a = b := by
  let e := pullback.lift a b over
  let δ := pullback.diagonal p
  have eq : (j ≫ a) ≫ δ = j ≫ e := by
    apply pullback.hom_ext
    · simp [δ, e]
    · simp [δ, e, agree]
  have sub : Set.range e ⊆ Set.range δ := by
    rintro _ ⟨x, rfl⟩
    apply ((specializes_closedPoint (R := R) x).map e.continuous).mem_open
      δ.isOpenEmbedding.isOpen_range
    obtain ⟨w, hw⟩ := hj
    exact ⟨(j ≫ a) w, by rw [← Scheme.Hom.comp_apply, eq, Scheme.Hom.comp_apply, hw]⟩
  have fac := IsOpenImmersion.lift_fac δ e sub
  calc
    a = e ≫ pullback.fst p p := (pullback.lift_fst ..).symm
    _ = e ≫ pullback.snd p p := by
      rw [← fac, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
    _ = b := pullback.lift_snd ..

def origin : space ℂ ⟶ space O :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := ℂ)))

theorem origin_closed : origin (closedPoint ℂ) = closedPoint O := by
  have : IsLocalHom (PowerSeries.constantCoeff (R := ℂ)) :=
    ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.mpr⟩
  exact Spec_closedPoint

theorem origin_over : origin ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C : ℂ →+* O)) = 𝟙 _ := by
  rw [origin, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a => PowerSeries.constantCoeff_C a)

theorem etale_unique (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π]
    {a b : space O ⟶ Z} (over : a ≫ p = b ≫ p)
    (base : a ≫ p ≫ π = Spec.map (CommRingCat.ofHom (PowerSeries.C : ℂ →+* O)))
    (agree : a (closedPoint O) = b (closedPoint O)) : a = b := by
  apply etale_rigid p origin ⟨_, origin_closed⟩ over
  apply ext_of_apply_closedPoint_eq (p ≫ π)
  · rw [Category.assoc, base, origin_over]
  · rw [Category.assoc, ← Category.assoc b, ← over, Category.assoc a, base, origin_over]
  · change a (origin (closedPoint ℂ)) = b (origin (closedPoint ℂ))
    rw [origin_closed, agree]

end Liu1912.CurveScheme

