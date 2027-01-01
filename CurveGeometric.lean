module

public import CurveRegularModel
public import CurveCounts
public import CurveQuotientDesc
public import CurveQuotientFormal
public import CurveSchemeComparison

/-! Liu v3, pp. 371–372 and 383–384. Entry points starting from a
smooth proper model and its regular open. The stabilizer condition
is supplied by Lemma 19.4(2). The ramification indices, maps of
completed rings and parameter formulas are conclusions. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient Quadratic

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G]
  {f : Y ⟶ X} {ρ : G →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U)
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (y : Y) (hx : IsClosed {f y}) (t : completedAt (f y)) (ht : Irreducible t)

include hx ht in
theorem RegularPart.local_geometry (I : Type) [Finite I] [MulAction G I]
    [MulAction.IsPretransitive G I] :
    letI := (reg.curves π hdim hdimY).2.2.1
    ∃ d : completedAt (f y) ≃+* O, ComplexDisc π (f y) d ∧ d t = PowerSeries.X ∧
      ((∀ g, (ρ g).asIso.hom y = y → g = 1) →
        ∃ dc : completedAt y ≃+* O, OrdinaryChart π f y t d dc ∧
          Irreducible (stalkPull f y t) ∧ dc (stalkPull f y t) = PowerSeries.X ∧
          Ordinary ρ f hf I y π d dc) ∧
      (∀ s : G, s ≠ 1 → ∀ h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s,
        ∃ (dc : completedAt y ≃+* O) (u : completedAt y),
          BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
          Irreducible u ∧ dc u = PowerSeries.X ∧ stalkPull f y t = u ^ 2 ∧
          completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
          (∀ w : completedAt y, stalkPull f y t = w ^ 2 → w = u ∨ w = -u) ∧
          Reflected ρ f hf I y π d dc s) := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  obtain ⟨d, hd, he, unr, ram⟩ := geometric_parameters π f hdim ρ hf reg.affine_orbit y hx t ht
  refine ⟨d, hd, he, fun h => ?_, fun s hs h => ?_⟩
  · obtain ⟨dc, C, hi, hu⟩ := unr h
    exact ⟨dc, C, hi, hu, CurveQuotient.ordinary ρ f hf I y π hdim reg.affine_orbit hx h C⟩
  · obtain ⟨dc, u, C, hi, hu, e, hneg, un⟩ := ram s hs h
    exact ⟨dc, u, C, hi, hu, e, hneg, un, reflected ρ f hf I y π hdim reg.affine_orbit hx s h C⟩


variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]

include hx ht in
/-- One and the same choice of coordinates gives the geometric formulas
and the source comparison on every affine neighbourhood. -/
theorem RegularPart.ramified_source (b : Branch T) (s : G)
    (h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s) (hs : ∀ j, s • j = b.s j) :
    letI := (reg.curves π hdim hdimY).2.2.1
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) (u : completedAt y),
      BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
      Irreducible u ∧ dc u = PowerSeries.X ∧ stalkPull f y t = u ^ 2 ∧
      completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
      Reflected ρ f hf (Fin n) y π d dc s ∧
      RamifiedOn π f ρ hf y b s d dc hs := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  obtain ⟨d, dc, u, C, hi, hu, e, hneg, H⟩ :=
    ramified_on_curve π f hdim ρ hf reg.affine_orbit y hx t ht b s h hs
  exact ⟨d, dc, u, C, hi, hu, e, hneg,
    reflected ρ f hf _ y π hdim reg.affine_orbit hx s h C, H⟩

include hx ht in
theorem RegularPart.ordinary_source (h : ∀ g, (ρ g).asIso.hom y = y → g = 1) :
    letI := (reg.curves π hdim hdimY).2.2.1
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O),
      OrdinaryChart π f y t d dc ∧ Irreducible (stalkPull f y t) ∧
      dc (stalkPull f y t) = PowerSeries.X ∧ Ordinary ρ f hf (Fin n) y π d dc ∧
      OrdinaryOn (n := n) π f ρ hf y d dc := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  obtain ⟨d, dc, C, hi, hu, H⟩ :=
    unramified_on_curve (n := n) π f hdim ρ hf reg.affine_orbit y hx t ht h
  exact ⟨d, dc, C, hi, hu, CurveQuotient.ordinary ρ f hf _ y π hdim reg.affine_orbit hx h C, H⟩


end Liu1912.CurveScheme
