module

public import CurveSchemeChart
public import CurveSchemeSmooth
public import CurveGenericScheme

/-! Liu v3, Construction 19.3(1), Lemma 19.4(2), and the parameter
in Proposition 19.13. The étale open is auxiliary. The point at which
we complete may be outside it. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hdim : topologicalKrullDim X = 1)
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

/-- Restrict the étale Galois cover of Construction 19.3(1) to any
nonempty affine open in its domain of definition. -/
def EtaleOrbit : Prop :=
  ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧ Etale (f ∣_ U) ∧
    ∀ y : Y, f y ∈ U → IsClosed {f y} →
      ∀ z : Y, f z = f y → ∃! g : G, (ρ g).asIso.hom y = z

variable (he : EtaleOrbit f ρ)

include π hdim hf he in
theorem galois_of_open :
    letI := (genericPull f).toAlgebra
    letI := fieldAction ρ
    IsGaloisGroup G X.functionField Y.functionField := by
  obtain ⟨U, hU, ⟨a⟩, et, tor⟩ := he
  have := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints (Z := (U : Set X))
    ⟨a.val, a.property⟩ U.isOpen.isLocallyClosed
  obtain ⟨y, rfl⟩ := f.surjective x
  exact galois_generic_of_torsor ρ f hf hU y hx (tor y hx hc) π hdim.le
    (smooth_normal π hdim.le) hc

variable [Smooth (f ≫ π)] (y : Y) (hx : IsClosed {f y})
  (t : completedAt (f y)) (ht : Irreducible t)

include hf he hdim hx ht in
/-- Fix the actual base parameter first. Both formulas refer to morphisms
of completed stalks. No assumption of étaleness is made at y. -/
theorem geometric_parameters :
    ∃ d : completedAt (f y) ≃+* O, ComplexDisc π (f y) d ∧ d t = PowerSeries.X ∧
      ((∀ g, (ρ g).asIso.hom y = y → g = 1) →
        ∃ dc : completedAt y ≃+* O, OrdinaryChart π f y t d dc ∧
          Irreducible (stalkPull f y t) ∧ dc (stalkPull f y t) = PowerSeries.X) ∧
      (∀ s : G, s ≠ 1 → ∀ h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s,
        ∃ (dc : completedAt y ≃+* O) (u : completedAt y),
          BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
          Irreducible u ∧ dc u = PowerSeries.X ∧ stalkPull f y t = u ^ 2 ∧
          completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
          ∀ w : completedAt y, stalkPull f y t = w ^ 2 → w = u ∨ w = -u) := by
  have hn := smooth_normal π hdim.le
  obtain ⟨d, hd, e⟩ := disc_of_parameter π hdim hn (f y) hx t ht
  obtain ⟨unr, ram⟩ := charts π f hdim hn (smooth_normal_above π f hdim.le) ρ hf
    (galois_of_open π f hdim ρ hf he) y hx t d hd e
  refine ⟨d, hd, e, fun h => ?_, fun s hs h => ?_⟩
  · obtain ⟨dc, hc⟩ := unr h
    exact ⟨dc, hc, hc.parameter_above⟩
  · obtain ⟨dc, hc⟩ := ram s hs h
    obtain ⟨u, hu⟩ := hc.square
    exact ⟨dc, u, hc, hu⟩

end Liu1912.CurveScheme
