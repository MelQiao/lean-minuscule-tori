module

public import CurveSchemeChart
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Reflection of ideal identities from the completed local chart to
the original scheme stalk. Nothing asserts that the chosen formal
square root itself is a rational function. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic Curve IsLocalRing

variable {X Y : Scheme.{0}} {x : X} {y : Y} {f : Y ⟶ X}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {d : completedAt x ≃+* O} {dc : completedAt y ≃+* O}

theorem chart_reflect (d : completedAt x ≃+* O) :
    Function.Injective (Ideal.map (chartMap (maximalIdeal (X.presheaf.stalk x)) d)) := by
  have : Module.FaithfullyFlat (X.presheaf.stalk x) (completedAt x) :=
    .of_flat_of_isLocalHom
  intro I J eq
  simp only [chartMap, ← Ideal.map_map] at eq
  have e := congrArg (Ideal.comap d.toRingHom) eq
  rw [Ideal.comap_map_of_bijective d.toRingHom d.bijective, Ideal.comap_map_of_bijective d.toRingHom d.bijective] at e
  have h := congrArg (Ideal.comap (algebraMap (X.presheaf.stalk x) (completedAt x))) e
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat] at h

theorem stalk_parameter_iff (d : completedAt x ≃+* O) (a : X.presheaf.stalk x) :
    Ideal.span {a} = maximalIdeal (X.presheaf.stalk x) ↔
      Irreducible (algebraMap (X.presheaf.stalk x) (completedAt x) a) := by
  rw [← (chart_reflect d).eq_iff, Ideal.map_span, Set.image_singleton, ideal_chart,
    Ideal.span_singleton_eq_span_singleton, ← MulEquiv.irreducible_iff d]
  exact ⟨fun h => h.symm.irreducible PowerSeries.irreducible_X,
    fun h => IsDiscreteValuationRing.associated_of_irreducible O h PowerSeries.irreducible_X⟩

theorem stalk_index (f : Y ⟶ X) {d : completedAt (f y) ≃+* O}
    {σ : O →+* O} {n : ℕ} (e : σ PowerSeries.X = PowerSeries.X ^ n)
    (h : ∀ a, dc (stalkPull f y a) = σ (d a)) :
    (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
      maximalIdeal (Y.presheaf.stalk y) ^ n := by
  let p := maximalIdeal (X.presheaf.stalk (f y))
  let q := maximalIdeal (Y.presheaf.stalk y)
  have comm : (chartMap q dc).comp (f.stalkMap y).hom = σ.comp (chartMap p d) := by
    apply RingHom.ext
    intro a
    have ha := h (algebraMap (X.presheaf.stalk (f y)) _ a)
    rw [stalkPull, FormalMap.pull_affine] at ha
    exact ha
  apply chart_reflect dc
  rw [Ideal.map_map, comm, ← Ideal.map_map, ideal_chart, Ideal.map_span,
    Set.image_singleton, e, Ideal.map_pow, ideal_chart, Ideal.span_singleton_pow]


theorem point_index (f : Y ⟶ X) (hy : f y = x)
    {σ : O →+* O} {n : ℕ} (e : σ PowerSeries.X = PowerSeries.X ^ n)
    (h : ∀ a, dc (completedPull f hy a) = σ (d a)) :
    (maximalIdeal (X.presheaf.stalk x)).map (pointPull f hy) =
      maximalIdeal (Y.presheaf.stalk y) ^ n := by
  subst x
  rw [completedPull_rfl] at h
  simpa only [pointPull, TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp] using stalk_index f e h

theorem identity_X : RingHom.id O PowerSeries.X = PowerSeries.X ^ 1 := by
  rw [RingHom.id_apply, pow_one]

variable {π : X ⟶ Spec (.of ℂ)} {t : completedAt (f y)}
    {d₀ : completedAt (f y) ≃+* O} {s : Y ⟶ Y} {hs : s y = y}

theorem BranchChart.stalk (C : BranchChart π f y t s hs d₀ dc) :
    (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
      maximalIdeal (Y.presheaf.stalk y) ^ 2 :=
  stalk_index f discBaseChange_X C.pull

theorem OrdinaryChart.stalk (C : OrdinaryChart π f y t d₀ dc) :
    (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
      maximalIdeal (Y.presheaf.stalk y) :=
  (stalk_index f identity_X C.pull).trans (pow_one _)


end Liu1912.CurveScheme
