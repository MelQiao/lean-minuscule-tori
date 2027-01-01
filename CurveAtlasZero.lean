module

public import CurveAtlas

/-! Locate the zero of a prescribed root on one proper component from
the actual regular-open sections. Only a single point in the complement
of the regular locus is used, with no hypothesis on the monodromy there. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme
open CurveGlobal

variable {X Y V A : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}
    {R : Type} [Fintype R] {α : R → P} {d : D} {U : X.Opens}
    (L : Atlas q τ U d α)
    [Algebra.IsIntegral D P] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] (hdim : topologicalKrullDim X = 1)
    (k : A ⟶ Y) [IsOpenImmersion k] (l : A ⟶ V) {a : A} (ha : k a = genericPoint Y)
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] (sq : k ≫ f = l ≫ q)
    [Smooth (f ≫ π)] (hd : algebraMap D P d = ∏ b, α b)

include π hdim hd in
omit [IsProper π] [Smooth π] in
theorem Atlas.extend (y : Y) (hx : IsClosed {f y}) :
    ∃ w : P →+* Y.presheaf.stalk y,
      (∀ c, algebraMap (Y.presheaf.stalk y) Y.functionField (w c) =
        read k l ha f sq (L.frame (f y) hx) c) ∧
      (∏ b, w (α b)) = pointPull f rfl ((L.frame (f y) hx).base d) := by
  have := smooth_normal_above π f hdim.le y
  let F := L.frame (f y) hx
  obtain ⟨w, hw, _⟩ := extend_invariants ((pointPull f (y := y) rfl).comp F.base)
    (read k l ha f sq F)
    (fun c => (read_over k l ha f sq F c).trans (genericPull_point f rfl (F.base c)))
  refine ⟨w, hw, ?_⟩
  rw [← map_prod, ← hd]
  apply IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  exact (hw _).trans ((read_over k l ha f sq F d).trans (genericPull_point f rfl _))

include π hdim hd in
set_option maxHeartbeats 1000000 in
theorem Atlas.root_zero (x : X) (hx : IsClosed {x}) (hu : x ∉ U) (c : R) :
    ∃ (y : Y) (hc : IsClosed {f y}), f y ∉ U ∧
      ∃ b : Y.presheaf.stalk y,
      algebraMap _ Y.functionField b = read k l ha f sq (L.frame (f y) hc) (α c) ∧ ¬ IsUnit b := by
  choose w hw hprod using fun y hy => L.extend π hdim k l ha f sq hd y (image_closed f y hy)
  let r (y : Y) (hy : IsClosed {y}) (b : R) := w y hy (α b)
  have trans (y : Y) (hy : IsClosed {y}) (z : Y) (hz : IsClosed {z}) :
      ∃ u : Y.functionField, u ≠ 0 ∧ ∀ b,
        algebraMap (Y.presheaf.stalk y) Y.functionField (r y hy b) =
        u * algebraMap (Y.presheaf.stalk z) Y.functionField (r z hz b) := by
    simp only [r, hw]
    exact read_change k l ha f sq _ α _ (L.transition _ _ _ _)
  have one : ∃ (z : Y) (hz : IsClosed {z}), (∏ b, r z hz b) ≠ 0 ∧ ¬ IsUnit (∏ b, r z hz b) := by
    obtain ⟨z, rfl⟩ := f.surjective x
    refine ⟨z, fibre_closed f z hx, ?_⟩
    simp only [r, hprod]
    exact L.pulled_zero π hdim f z hx hu
  obtain ⟨y, hy, hn⟩ := exists_root_zero (f ≫ π) r trans one c
  refine ⟨y, image_closed f y hy, fun e => hn ?_, r y hy c, hw y hy _, hn⟩
  have h : IsUnit (∏ b, r y hy b) := by
    simp only [r, hprod]
    exact (L.regular _ _ e).map _
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)) h

end Liu1912.Cartan
