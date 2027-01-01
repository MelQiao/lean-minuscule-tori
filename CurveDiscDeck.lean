module

public import CurveTameParameter
public import CurveQuotientChart

/-! Every automorphism of the geometric upper disc over the base lifts
uniquely to a deck transformation with the specified centre. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Curve Quadratic CurveGlobal

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [IsLocallyNoetherian Y]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  [IsSeparated (f ≫ π)] (hdim : topologicalKrullDim X = 1)
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (he : EtaleOrbit f ρ)
  (y : Y) (dc : completedAt y ≃+* O) (hdc : ComplexDisc (f ≫ π) y dc)
  (a : O ≃+* O) (ha : ∀ x, a (dc (stalkPull f y x)) = dc (stalkPull f y x))

include hdim hf he hdc ha in
set_option maxHeartbeats 1200000 in
theorem disc_deck :
    ∃! g : G, ∃ h : (ρ g).asIso.hom y = y, ∀ z,
      dc (completedPull (ρ g).asIso.hom h z) = a (dc z) := by
  let v := expansion dc
  let w := (discLift a).toRingHom.comp v
  have base : w.comp (genericPull f) = v.comp (genericPull f) := by
    apply IsFractionRing.ringHom_ext (A := X.presheaf.stalk (f y))
    intro r
    simp only [w, v, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [genericPull_point f rfl, expansion_stalk, discLift_coe]
    have hr := ha (algebraMap (X.presheaf.stalk (f y)) _ r)
    rw [← completedPull_rfl, completedPull, FormalMap.pull_affine] at hr
    exact congrArg (HahnSeries.ofPowerSeries ℤ ℂ) hr
  obtain ⟨g, hg, hu⟩ := geometric_orbit π f hdim ρ hf he v w (DFunLike.congr_fun base)
  let j := (ρ g).asIso.hom
  let d' : completedAt (j y) ≃+* O := (openPull j rfl).trans dc
  have hd' : ComplexDisc (f ≫ π) (j y) d' := by
    intro z
    change dc (completedPull j rfl _) = _
    rw [completedPull_rfl, germConstant_pull, ← Category.assoc, show j ≫ f = f from hf g]
    exact hdc z
  have he' : ComplexDisc (f ≫ π) y (dc.trans a) := by
    intro z
    rw [RingEquiv.trans_apply, ← germConstant_pull π f, ha, germConstant_pull, hdc]
  have eq : expansion d' = expansion (dc.trans a) := by
    apply RingHom.ext
    intro z
    have h := expansion_pull j rfl d' dc (RingHom.id L) (fun _ => rfl) z
    rw [RingHom.id_apply] at h
    have ha' : dc.symm.trans (dc.trans a) = a := by
      ext z
      simp
    rw [expansion_change dc (dc.trans a) z, ha']
    exact h.symm.trans (hg z).symm
  have hy := centre_unique (f ≫ π) hd' he' eq
  refine ⟨g, ⟨hy, completed_of_expansion j hy dc dc a.toRingHom (discLift a).toRingHom
    (fun z => (discLift_coe a z).symm) (fun z => (hg z).symm)⟩, ?_⟩
  rintro k ⟨hk, h⟩
  apply hu
  intro z
  exact (expansion_pull _ hk dc dc (discLift a).toRingHom
    (fun r => by rw [h]; exact (discLift_coe a _).symm) z).symm

end Liu1912.CurveScheme
