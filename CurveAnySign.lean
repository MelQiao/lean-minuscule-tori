module

public import CurveBothSigns

/-! Either solution of the prescribed square equation gives the
punctured point, quotient charts and universal comparison in that sign. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic Curve CurveSpec CurveQuotient
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] [Smooth (f ≫ π)]
  (hdim : topologicalKrullDim X = 1)
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (he : EtaleOrbit f ρ)
  (y : Y) (hx : IsClosed {f y}) (t : completedAt (f y)) (ht : Irreducible t)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  (b : Branch T) (s : G)
  (h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s)
  (hs : ∀ i, s • i = b.s i)
  {V : Scheme.{0}} [Nonempty V] {U : X.Opens} (p : V ⟶ U.toScheme)
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : i ≫ f = p ≫ U.ι)
  (τ : G →* Aut V) (hiτ : ∀ a, i ≫ (ρ a).asIso.hom = (τ a).asIso.hom ≫ i)

def SignedComparison (d : completedAt (f y) ≃+* O) (v : completedAt y) : Prop :=
    Irreducible v ∧ v ≠ -v ∧ completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) v = -v ∧
    ∃! w : completedAt y ≃+* O,
      BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d w ∧
      w v = PowerSeries.X ∧ (w.trans discTwist) (-v) = PowerSeries.X ∧
      (∀ j : space O ⟶ V, j ≫ i ≠ formalDisc w) ∧
      (∃! j : space L ⟶ V, j ≫ i = puncturedDisc w ∧
         j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d ∧
         j ≫ (τ s).asIso.hom = conjugation ≫ j ∧
         j ≫ p ≫ U.ι ≫ π =
           Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C))) ∧
      RamifiedOn π f ρ hf y b s d w hs ∧
      ∃ J : Reflected ρ f hf (Fin n) y π d w s, FixedBase.RamifiedWeil π f ρ hf y b hs J

include hdim he hx hi hiτ in
theorem BranchChart.full {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
    (C : BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc)
    (hn : f y ∉ U) (v : completedAt y) (hv : stalkPull f y t = v ^ 2) :
    SignedComparison π f ρ hf y t b s h hs p i τ d v := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨irr, neg, w, ⟨c, hw, hw'⟩, _⟩ := C.both_signs v hv
  obtain ⟨miss, point⟩ := c.open_point p i hi (τ s).asIso.hom (hiτ s) hn
  have A := ramified_from_chart π f hdim ρ hf he y hx b s h hs c.pull
  have J := reflected ρ f hf (Fin n) y π hdim he hx s h c
  exact ⟨irr, FixedBase.distinct_signs w hw, neg, w, ⟨c, hw, hw', miss, point, A, J,
    weil_at_ramified π f ρ hf y hx A J⟩, fun w' hw' => hw'.1.above.unique c.above hw'.2.1 hw⟩

include hdim hi hiτ in
theorem FixedBase.ForParameter.every_square {x : X} {t₀ : completedAt x}
    {simple : Fin r → G}
    (H : FixedBase.ForParameter π f ρ hf p i τ T simple x t₀)
    (reg : RegularPart f ρ U) (closed : IsClosed {x}) (hn : x ∉ U) :
    ∃! d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t₀ = PowerSeries.X ∧
      ∀ (y : Y) (hy : f y = x),
        (∃ u : completedAt y, completedPull f hy t₀ = u ^ 2) ∧
        ∃! s : G, s ≠ 1 ∧ Table.IsReflection simple s ∧
          ∃ (h : ExactInertia ρ y s) (b : Branch T) (hb : ∀ j, s • j = b.s j),
          ∀ v, completedPull f hy t₀ = v ^ 2 →
            SignedComparison π f ρ hf y (hy.symm ▸ t₀) b s h hb p i τ (hy.symm ▸ d) v := by
  obtain ⟨d, ⟨hd, ht, src⟩, _⟩ := H
  refine ⟨d, ⟨hd, ht, ?_⟩, fun d' h' => h'.1.unique hd h'.2.1 ht⟩
  intro y hy
  subst x
  obtain ⟨s, ⟨ne, refl, h, b, hb, u, dc, above, _, _, sq, _, _, pull, inertia, _⟩, _⟩ :=
    (src y rfl).2 hn
  refine ⟨⟨u, sq⟩, s, ⟨ne, refl, h, b, hb, ?_⟩, ?_⟩
  · rw [completedPull_rfl] at pull ⊢
    have C : BranchChart π f y t₀ (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc :=
      ⟨hd, above, ht, pull, inertia⟩
    exact C.full π f hdim ρ hf reg.affine_orbit y closed t₀ b s h hb p i hi τ hiτ hn
  · rintro a ⟨hne, _, e, _⟩
    exact ((h a).mp ((e _).mpr (.inr rfl))).resolve_left hne

end Liu1912.CurveScheme

