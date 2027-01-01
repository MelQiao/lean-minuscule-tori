module

public import CurveBranchInput
public import CurvePointsOver

/-! Liu v3, Step 2. The same base parameter, the same upper disc and
the same punctured point give the ramification equations, the two
quotient maps and the input for the Weil comparison on all affines. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient CurveSpec Quadratic

variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  {f : Y ⟶ X} {ρ : G →* Aut Y} {U : X.Opens}
  (π : X ⟶ Spec (.of ℂ)) (p : V ⟶ U.toScheme) (i : V ⟶ Y) (τ : G →* Aut V)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

section
variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  [MulAction.IsPretransitive G (Fin n)] (y : Y) (t : completedAt (f y))

/-- This is an assertion about all choices of the uniformizer on X.
The index of the closed point is y and no chart over it is supplied. -/
def SourceAt (T : Table n r k) (simple : Fin r → G) : Prop :=
  ∃! d : completedAt (f y) ≃+* O, ComplexDisc π (f y) d ∧ d t = PowerSeries.X ∧
    (f y ∈ U →
      (∀ g, (ρ g).asIso.hom y = y → g = 1) ∧
      ∃ dc : completedAt y ≃+* O,
        OrdinaryChart π f y t d dc ∧ Irreducible (stalkPull f y t) ∧
        dc (stalkPull f y t) = PowerSeries.X ∧ Ordinary ρ f hf (Fin n) y π d dc ∧
        OrdinaryOn (n := n) π f ρ hf y d dc ∧
        ∃! j : space O ⟶ V, j ≫ i = formalDisc dc ∧ j ≫ p ≫ U.ι = formalDisc d ∧
          (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ)) ≫ j) ≫ i =
            puncturedDisc dc) ∧
    (f y ∉ U → ∃! s : G, Table.IsReflection simple s ∧
      ∃ (h : ExactInertia ρ y s) (b : Branch T) (hs : ∀ j, s • j = b.s j)
        (dc : completedAt y ≃+* O) (u : completedAt y),
        BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
        Irreducible u ∧ dc u = PowerSeries.X ∧ stalkPull f y t = u ^ 2 ∧
        completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
        (∀ a : completedAt y, stalkPull f y t = a ^ 2 → a = u ∨ a = -u) ∧
        Reflected ρ f hf (Fin n) y π d dc s ∧ RamifiedOn π f ρ hf y b s d dc hs ∧
        (∀ j : space O ⟶ V, j ≫ i ≠ formalDisc dc) ∧
        ∃! j : space L ⟶ V, j ≫ i = puncturedDisc dc ∧
          j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d ∧
          j ≫ (τ s).asIso.hom = conjugation ≫ j ∧
          j ≫ p ≫ U.ι ≫ π =
            Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C)))

end

variable (reg : RegularPart f ρ U)
  [Smooth π] [IsProper π] [ConnectedSpace X]
  [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  [AlgebraicGeometry.IsFinite p] [Nonempty V] [IsOpenImmersion i]
  (hi : DenseRange i) (hc : i ≫ f = p ≫ U.ι)
  (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
  (hl : T.LocalData) (a : Fin r → G) (ha : ∀ i j, a i • j = T.s i j)
  [MulAction.IsPretransitive G (Fin n)]
  (y : Y) (hx : IsClosed {f y}) (t : completedAt (f y)) (ht : Irreducible t)

include hi hc hτ hl ha hx ht in
set_option maxHeartbeats 1800000 in
theorem RegularPart.source_at
    (branch : f y ∉ U → ∃ s, Table.IsReflection a s ∧ ExactInertia ρ y s) :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    SourceAt π p i τ hf y t T a := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨d, hd, he⟩ := disc_of_parameter π hdim (smooth_normal π hdim.le) (f y) hx t ht
  refine ⟨d, ⟨hd, he, fun hu => ?_, fun hu => ?_⟩, fun e h => h.1.unique hd h.2.1 he⟩
  · have h (g : G) (e : (ρ g).asIso.hom y = y) : g = 1 := by
      apply (reg.orbit y hu hx y rfl).unique e
      rw [map_one]
      rfl
    obtain ⟨v, dc, C, h₁, h₂, H, A⟩ := reg.ordinary_source (n := n) π hdim hdimY hf y hx t ht h
    have hv := C.base.unique hd C.parameter he
    subst v
    obtain ⟨e, hι, _⟩ := identify_preimage f U p i hi hc
    have hy : y ∈ Set.range i := by
      rw [← hι]
      obtain ⟨v, hv⟩ := e.hom.surjective ⟨y, hu⟩
      exact ⟨v, by rw [Scheme.Hom.comp_apply, hv]; rfl⟩
    exact ⟨h, dc, C, h₁, h₂, H, A, C.open_point p i hc hy⟩
  · obtain ⟨s, hs, h⟩ := branch hu
    obtain ⟨_, b, hsb⟩ := Table.branch_of_reflection hl a ha hs
    obtain ⟨v, dc, _, C, _, _, _, _, H, A⟩ :=
      reg.ramified_source π hdim hdimY hf y hx t ht b s h hsb
    have hv := C.base.unique hd C.parameter he
    subst v
    obtain ⟨u, hirr, heq, hsq, hneg, huniq⟩ := C.square
    refine ⟨s, ⟨hs, h, b, hsb, dc, u, C, hirr, heq, hsq, hneg, huniq, H, A,
      C.open_point p i hc (τ s).asIso.hom (hτ s) hu⟩, ?_⟩
    rintro g ⟨hg, hg', _⟩
    exact ((h g).mp ((hg' g).mpr (.inr rfl))).resolve_left
      (Table.branch_of_reflection hl a ha hg).1

end Liu1912.CurveScheme
