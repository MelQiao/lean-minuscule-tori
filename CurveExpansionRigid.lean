module

public import CurveGenericPoint
public import CurveRecover

/-! A Laurent expansion determines its centre on a separated curve
and the entire formal coordinate. A commutative square on rational
functions already forces the corresponding square on completed stalks. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme Curve CurveSpec Quadratic IsLocalRing

variable {X Y : Scheme.{0}} {x z : X} {y : Y}

theorem puncture_dominant :
    IsDominant (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ))) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (HahnSeries.ofPowerSeries ℤ ℂ))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot (HahnSeries.ofPowerSeries ℤ ℂ)).mp
      HahnSeries.ofPowerSeries_injective]
  exact bot_le

variable [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]

theorem centre_unique (π : X ⟶ Spec (.of ℂ)) [IsSeparated π]
    {v : completedAt x ≃+* O} {w : completedAt z ≃+* O}
    (hv : ComplexDisc π x v) (hw : ComplexDisc π z w)
    (h : expansion v = expansion w) : x = z := by
  have he : puncturedDisc v = puncturedDisc w := by
    rw [puncturedDisc_generic, puncturedDisc_generic, h]
  have := puncture_dominant
  have eq : formalDisc v = formalDisc w :=
    ext_of_isDominant_of_isSeparated π (hv.formal_over.trans hw.formal_over.symm)
      (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ))) he
  rw [← formalDisc_closed v, eq, formalDisc_closed]

omit [AlgebraicGeometry.IsIntegral X] in
theorem complete_ext (x : X) {v w : completedAt x →+* O}
    (a : X.presheaf.stalk x →+* O) [IsLocalHom a]
    (hv : ∀ z, v (algebraMap (X.presheaf.stalk x) _ z) = a z)
    (hw : ∀ z, w (algebraMap (X.presheaf.stalk x) _ z) = a z) : v = w :=
  (extend_disc (maximalIdeal (X.presheaf.stalk x)) a
    (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le a))).unique hv hw

theorem expansion_injective (x : X) :
    Function.Injective (expansion (x := x)) := by
  intro v w h
  let a := v.toRingHom.comp (algebraMap (X.presheaf.stalk x) (completedAt x))
  have : IsLocalHom v.toRingHom := isLocalHom_toRingHom v
  have : IsLocalHom a := RingHom.isLocalHom_comp _ _
  apply RingEquiv.toRingHom_injective
  apply complete_ext x a (fun _ => rfl)
  intro z
  have he := DFunLike.congr_fun h (algebraMap (X.presheaf.stalk x) X.functionField z)
  rw [expansion_stalk, expansion_stalk] at he
  exact HahnSeries.ofPowerSeries_injective he.symm

variable [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] (h : f y = x)
    (v : completedAt x ≃+* O) (w : completedAt y ≃+* O)

theorem completed_of_expansion (r : O →+* O) (τ : L →+* L)
    (hτ : ∀ a : O, (r a : L) = τ (a : L))
    (he : ∀ z, expansion w (genericPull f z) = τ (expansion v z)) :
    ∀ z, w (completedPull f h z) = r (v z) := by
  let a := w.toRingHom.comp ((algebraMap (Y.presheaf.stalk y) (completedAt y)).comp
    (pointPull f h))
  have : IsLocalHom w.toRingHom := isLocalHom_toRingHom w
  have := local_pointPull f h
  have := RingHom.isLocalHom_comp (algebraMap (Y.presheaf.stalk y) (completedAt y))
    (pointPull f h)
  have : IsLocalHom a := RingHom.isLocalHom_comp _ _
  have eq : w.toRingHom.comp (completedPull f h) = r.comp v.toRingHom := by
    apply complete_ext x a
    · intro z
      rw [RingHom.comp_apply, completedPull, FormalMap.pull_affine]
      rfl
    · intro z
      have hz := he (algebraMap (X.presheaf.stalk x) X.functionField z)
      rw [genericPull_point f h, expansion_stalk, expansion_stalk, ← hτ] at hz
      exact HahnSeries.ofPowerSeries_injective hz.symm
  exact DFunLike.congr_fun eq

end Liu1912.CurveGlobal
