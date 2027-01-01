module

public import CurveWeilAtPoint
public import CurveAtPoint
public import CurveOddUnit

/-! One bottom parameter, one bottom chart, and the two local
comparisons at every point above it. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.FixedBase
open AlgebraicGeometry CategoryTheory CurveQuotient Quadratic CurveSpec
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {U : X.Opens} (p : V ⟶ U.toScheme) (i : V ⟶ Y) (τ : G →* Aut V)
  {n r : ℕ} [NeZero n] {k : ℤ} (T : Table n r k) [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)] (simple : Fin r → G)

omit [AlgebraicGeometry.IsIntegral Y] in
theorem distinct_signs {y : Y} (dc : completedAt y ≃+* O) {u : completedAt y}
    (hu : dc u = PowerSeries.X) : u ≠ -u := by
  intro h
  have he := congrArg dc h.symm
  rw [map_neg, hu] at he
  have hc := congrArg (PowerSeries.coeff 1) he
  rw [map_neg, PowerSeries.coeff_X, ite_eq_left rfl] at hc
  exact one_ne_zero (neg_eq_self.mp hc)

/-- The single base coordinate works simultaneously at all points above x.
All comparisons use the same upper coordinate as the displayed equations. -/
def ForParameter (x : X) (t : completedAt x) : Prop :=
  ∃! d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t = PowerSeries.X ∧
    ∀ (y : Y) (hy : f y = x),
    (x ∈ U →
      (∀ g, (ρ g).asIso.hom y = y → g = 1) ∧
      let u := completedPull f hy t
      Irreducible u ∧
      ∃! dc : completedAt y ≃+* O,
        ComplexDisc (f ≫ π) y dc ∧ dc u = PowerSeries.X ∧
        (∀ a, dc (completedPull f hy a) = d a) ∧
        (∀ j : Fin n, TwoMaps ρ f hf y j π (hy.symm ▸ d) dc (RingHom.id O) (RingHom.id O)) ∧
        (∃! j : space O ⟶ V, j ≫ i = formalDisc dc ∧ j ≫ p ≫ U.ι = formalDisc d ∧
          (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ)) ≫ j) ≫ i =
            puncturedDisc dc) ∧
        OrdinaryOn (n := n) π f ρ hf y (hy.symm ▸ d) dc ∧
        ∃ J : Ordinary ρ f hf (Fin n) y π (hy.symm ▸ d) dc, OrdinaryWeil π f ρ hf y J) ∧
    (x ∉ U → ∃! s : G, s ≠ 1 ∧ Table.IsReflection simple s ∧
      ∃ (e : ExactInertia ρ y s) (b : Branch T) (hb : ∀ j, s • j = b.s j)
        (u : completedAt y) (dc : completedAt y ≃+* O),
        ComplexDisc (f ≫ π) y dc ∧ Irreducible u ∧ dc u = PowerSeries.X ∧
        completedPull f hy t = u ^ 2 ∧
        u ≠ -u ∧ (∀ v, completedPull f hy t = v ^ 2 ↔ v = u ∨ v = -u) ∧
        (∀ a, dc (completedPull f hy a) = discBaseChange (d a)) ∧
        (∀ v, dc (completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) v) = discTwist (dc v)) ∧
        completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) u = -u ∧
        (∀ v, Irreducible v → completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) v = -v →
          ∀ w, completedPull f hy t = w ^ 2 → ∃! a, IsUnit a ∧ v = w * completedPull f hy a) ∧
        (∀ j : Fin n, s • j = j →
          TwoMaps ρ f hf y j π (hy.symm ▸ d) dc (RingHom.id O) discBaseChange) ∧
        (∀ j : Fin n, s • j ≠ j →
          TwoMaps ρ f hf y j π (hy.symm ▸ d) dc discBaseChange (RingHom.id O)) ∧
        (∀ j : space O ⟶ V, j ≫ i ≠ formalDisc dc) ∧
        (∃! j : space L ⟶ V, j ≫ i = puncturedDisc dc ∧
          j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d ∧
          j ≫ (τ s).asIso.hom = conjugation ≫ j ∧
          j ≫ p ≫ U.ι ≫ π =
            Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C))) ∧
        RamifiedOn π f ρ hf y b s (hy.symm ▸ d) dc hb ∧
        ∃ J : Reflected ρ f hf (Fin n) y π (hy.symm ▸ d) dc s, RamifiedWeil π f ρ hf y b hb J)

theorem specialize
    (src : ∀ y : Y, IsClosed {f y} →
      ∀ t : completedAt (f y), Irreducible t → SourceAt π p i τ hf y t T simple)
    (x : X) (hx : IsClosed {x}) (t : completedAt x) (ht : Irreducible t) :
    ForParameter π f ρ hf p i τ T simple x t := by
  have base : ∃ d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t = PowerSeries.X := by
    obtain ⟨w, rfl⟩ := f.surjective x
    obtain ⟨a, ⟨ha, hta, _⟩, _⟩ := src w hx t ht
    exact ⟨a, ha, hta⟩
  obtain ⟨d, hd, hdt⟩ := base
  refine ⟨d, ⟨hd, hdt, ?_⟩, fun a ha => ha.1.unique hd ha.2.1 hdt⟩
  intro y hy
  subst x
  obtain ⟨d', ⟨hd', hdt', ordinary, ramified⟩, _⟩ := src y hx t ht
  have eq := hd'.unique hd hdt' hdt
  subst d'
  rw [completedPull_rfl]
  constructor
  · intro hU
    obtain ⟨triv, dc, C, irr, hdc, J, A, point⟩ := ordinary hU
    exact ⟨triv, irr, dc, ⟨C.above, hdc, C.pull, J.maps, point, A, J,
      weil_at_ordinary π f ρ hf y hx A J⟩, fun e he => he.1.unique C.above he.2.1 hdc⟩
  · intro hU
    obtain ⟨s, ⟨hs, e, b, hb, dc, u, C, irr, hdc, sq, sign, uniq, J, A, miss, point⟩, _⟩ :=
      ramified hU
    have hn : s ≠ 1 := by
      obtain ⟨j, hj⟩ := Fibre.Affine.reflection_moves b
      intro h
      exact hj (by rw [← hb, h, one_smul])
    refine ⟨s, ⟨hn, hs, e, b, hb, u, dc, C.above, irr, hdc, sq, distinct_signs dc hdc,
      fun v => ⟨uniq v, ?_⟩, C.pull, C.inertia, sign, Cartan.odd_unit C,
      J.fixed, J.moved, miss, point, A, J, weil_at_ramified π f ρ hf y hx A J⟩, ?_⟩
    · rintro (rfl | rfl)
      · exact sq
      · rw [neg_sq, sq]
    · rintro a ⟨hne, _, he, _⟩
      exact ((e a).mp ((he a).mpr (.inr rfl))).resolve_left hne

end Liu1912.CurveScheme.FixedBase
