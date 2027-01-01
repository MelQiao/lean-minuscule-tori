module

public import CurveSchemeComparison

/-! Obtain the affine source description in a preassigned chart. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic Curve Fibre.Affine
open scoped Pointwise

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
  (hu : ∀ g, (ρ g).asIso.hom y = y → g = 1)

include hdim he hx h in
set_option maxHeartbeats 1000000 in
theorem ramified_from_chart {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
    (pull : ∀ a, dc (stalkPull f y a) = discBaseChange (d a)) :
    RamifiedOn π f ρ hf y b s d dc hs := by
  intro U hU hy
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Algebra.FiniteType ℂ Γ(X, U) := finiteType_sections π hU
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  have hn := smooth_normal π hdim.le
  have := dedekind_sections hU hdim.le hn
  have := dedekind_above f hU hdim.le (smooth_normal_above π f hdim.le)
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
  have hg : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) :=
    galois_sections ρ f hf hU hn (galois_of_open π f hdim ρ hf he)
  have := hg.commutes
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  obtain ⟨hm, hp⟩ := closed_prime hU ⟨f y, hy⟩ hx (by rw [hdim]; exact zero_lt_one)
  let c : p.primesOver Γ(Y, f ⁻¹ᵁ U) := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
  have hm' : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let a := sectionToStalk hU ⟨f y, hy⟩
  let v := sectionToStalk (hU.preimage f) ⟨y, hy⟩
  have stab (g : G) : g • c = c ↔ (ρ g).asIso.hom y = y :=
    Subtype.ext_iff.trans (deck_stabilizer ρ (stable_preimage ρ f hf U)
      (hU.preimage f) g ⟨y, hy⟩)
  have ha (g : G) : g • c = c ↔ g = 1 ∨ g = s := (stab g).trans (h g)
  refine ⟨hm, hm', hg, ha, ?_⟩
  refine ramified_in_chart G p hp c b s (a.trans d) ha hs (v.trans dc) ?_
  rw [baseMap_eq_pull]
  exact (pull_iff f hU (hU.preimage f) y hy d dc discBaseChange).mpr pull

end Liu1912.CurveScheme
