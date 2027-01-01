module

public import CurveGenericPoint

/-! Liu v3, Construction 19.3(3). Over a branch, the punctured disc
gives an actual point of the original étale cover. Its two projections
are related by exactly the deck action that acts on the completed stalk. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveSpec Curve Quadratic

variable {X Y V : Scheme.{0}} {x : X} {y : Y} {π : X ⟶ Spec (.of ℂ)}
  {f : Y ⟶ X} {t : completedAt (f y)}
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}

/-- The Laurent field on the base, written in the even subfield of the upper field. -/
def basePoint (e : completedAt x ≃+* O) : space K ⟶ X :=
  Spec.map (CommRingCat.ofHom evenField.toRingHom) ≫ puncturedDisc e

def conjugation : space L ⟶ space L := Spec.map (CommRingCat.ofHom twistEquiv.toRingHom)

theorem conjugation_over : conjugation ≫ CurveSpec.base K L = CurveSpec.base K L := by
  rw [conjugation, base, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun a => (fixed_iff a.val).mpr a.property)

theorem basePoint_pull (e : completedAt x ≃+* O) :
    CurveSpec.base K L ≫ basePoint e = Spec.map (CommRingCat.ofHom baseChange) ≫ puncturedDisc e := by
  rw [base, basePoint, ← Spec.map_comp_assoc]
  rfl

theorem formalDisc_lift [IsLocallyNoetherian X] (e : completedAt x ≃+* O)
    (i : V ⟶ X) [IsOpenImmersion i] (hx : x ∈ Set.range i) :
    ∃! j : space O ⟶ V, j ≫ i = formalDisc e := by
  have h : Set.range (formalDisc e) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint (R := O) z).map
      (formalDisc e).continuous).mem_open i.isOpenEmbedding.isOpen_range
        (by rwa [formalDisc_closed])
  exact ⟨IsOpenImmersion.lift i _ h, IsOpenImmersion.lift_fac _ _ _,
    fun j hj => (cancel_mono i).mp (hj.trans (IsOpenImmersion.lift_fac _ _ _).symm)⟩

theorem OrdinaryChart.over
    (C : OrdinaryChart π f y t d dc) : formalDisc dc ≫ f = formalDisc d := by
  have e := formalDisc_map f (rfl : f y = f y) d dc (RingHom.id O)
    (fun a => by rw [completedPull_rfl]; exact C.pull a)
  exact e.trans ((congrArg (· ≫ formalDisc d) (Spec.map_id (.of O))).trans (Category.id_comp _))

theorem OrdinaryChart.punctured (C : OrdinaryChart π f y t d dc) :
    puncturedDisc dc ≫ f = puncturedDisc d := by
  rw [puncturedDisc, Category.assoc, C.over]
  rfl

variable {g : Y ⟶ Y} {hg : g y = y}

theorem BranchChart.punctured (C : BranchChart π f y t g hg d dc) :
    puncturedDisc dc ≫ f = CurveSpec.base K L ≫ basePoint d := by
  rw [basePoint_pull]
  exact puncturedDisc_map f rfl d dc discBaseChange
    (fun a => by rw [completedPull_rfl]; exact C.pull a) baseChange coe_discBaseChange

theorem BranchChart.conjugate (C : BranchChart π f y t g hg d dc) :
    puncturedDisc dc ≫ g = conjugation ≫ puncturedDisc dc :=
  puncturedDisc_map g hg dc dc discTwist.toRingHom C.inertia twistEquiv.toRingHom coe_discTwist

variable {U : X.Opens} (p : V ⟶ U.toScheme) (i : V ⟶ Y) [IsOpenImmersion i]
  (hi : i ≫ f = p ≫ U.ι)

include hi in
omit [IsOpenImmersion i] in
theorem outside (hn : f y ∉ U) : y ∉ Set.range i := by
  rintro ⟨z, rfl⟩
  apply hn
  rw [← Scheme.Hom.comp_apply, hi]
  exact (p z).property

include hi in
theorem BranchChart.open_point [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral Y]
    [Nonempty V] (C : BranchChart π f y t g hg d dc)
    (a : V ⟶ V) (ha : i ≫ g = a ≫ i) (hn : f y ∉ U) :
    (∀ k : space O ⟶ V, k ≫ i ≠ formalDisc dc) ∧
    ∃! j : space L ⟶ V, j ≫ i = puncturedDisc dc ∧
      j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d ∧
      j ≫ a = conjugation ≫ j ∧
      j ≫ p ≫ U.ι ≫ π =
        Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C)) := by
  obtain ⟨j, hj, hu⟩ := puncturedDisc_lift dc i
  refine ⟨formalDisc_excluded dc i (outside p i hi hn), j, ⟨hj, ?_, ?_, ?_⟩,
    fun k hk => hu k hk.1⟩
  · rw [← hi, ← Category.assoc, hj, C.punctured]
  · rw [← cancel_mono i, Category.assoc, ← ha, ← Category.assoc, hj, C.conjugate,
      Category.assoc, hj]
  · rw [← Category.assoc p, ← hi, Category.assoc i, ← Category.assoc j, hj,
      C.above.punctured_over]

include hi in
theorem OrdinaryChart.open_point [IsLocallyNoetherian Y]
    (C : OrdinaryChart π f y t d dc) (hy : y ∈ Set.range i) :
    ∃! j : space O ⟶ V, j ≫ i = formalDisc dc ∧ j ≫ p ≫ U.ι = formalDisc d ∧
      (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ)) ≫ j) ≫ i =
        puncturedDisc dc := by
  obtain ⟨j, hj, hu⟩ := formalDisc_lift dc i hy
  refine ⟨j, ⟨hj, ?_, ?_⟩, fun k hk => hu k hk.1⟩
  · rw [← hi, ← Category.assoc, hj, C.over]
  · rw [Category.assoc, hj]
    rfl

end Liu1912.CurveScheme
