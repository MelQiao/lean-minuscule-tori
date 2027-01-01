module

public import CurveCover
public import CurveComparison

/-! Liu v3, p. 384. The same two stalk coordinates work on every affine
neighbourhood of the chosen base point. The action on functions and
the map to the downstairs field are induced by scheme morphisms. -/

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

def RamifiedOn (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O)
    (hs : ∀ i, s • i = b.s i) : Prop :=
    ∀ (U : X.Opens) (hU : IsAffineOpen U) (hy : f y ∈ U),
    letI := (constants π U).toAlgebra
    letI := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
    letI := (f.app U).hom.toAlgebra
    letI : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let c : p.primesOver Γ(Y, f ⁻¹ᵁ U) := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    ∃ (_ : p.IsMaximal) (_ : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal),
      ∃ (_ : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U)) (ha : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s),
      letI := quadraticScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
      RamifiedAt G p c b s ha hs ((sectionToStalk (hU.preimage f) ⟨y, hy⟩).trans dc)

include hdim he hx ht h hs in
set_option maxHeartbeats 1000000 in
theorem ramified_on_curve :
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) (u : completedAt y),
      BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
      Irreducible u ∧ dc u = PowerSeries.X ∧ stalkPull f y t = u ^ 2 ∧
      completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
      RamifiedOn π f ρ hf y b s d dc hs := by
  have hne : s ≠ 1 := by
    obtain ⟨j, hj⟩ := reflection_moves b
    intro e
    apply hj
    rw [← hs, e, one_smul]
  obtain ⟨d, _, _, _, ram⟩ := geometric_parameters π f hdim ρ hf he y hx t ht
  obtain ⟨dc, u, hc, hirr, hx', hsquare, hneg, _⟩ := ram s hne h
  refine ⟨d, dc, u, hc, hirr, hx', hsquare, hneg, ?_⟩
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
  exact (pull_iff f hU (hU.preimage f) y hy d dc discBaseChange).mpr hc.pull

def OrdinaryOn (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) : Prop :=
    ∀ (U : X.Opens) (hU : IsAffineOpen U) (hy : f y ∈ U),
    letI := (constants π U).toAlgebra
    letI := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
    letI := (f.app U).hom.toAlgebra
    letI : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let c : p.primesOver Γ(Y, f ⁻¹ᵁ U) := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    ∃ (_ : p.IsMaximal) (_ : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal),
      letI := splitScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
      UnramifiedAt (n := n) G p c ((sectionToStalk (hU.preimage f) ⟨y, hy⟩).trans dc)

include hdim he hx ht hu in
set_option maxHeartbeats 1000000 in
theorem unramified_on_curve :
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O),
      OrdinaryChart π f y t d dc ∧ Irreducible (stalkPull f y t) ∧
      dc (stalkPull f y t) = PowerSeries.X ∧ OrdinaryOn (n := n) π f ρ hf y d dc := by
  obtain ⟨d, _, _, unr, _⟩ := geometric_parameters π f hdim ρ hf he y hx t ht
  obtain ⟨dc, hc, hirr, hx'⟩ := unr hu
  refine ⟨d, dc, hc, hirr, hx', ?_⟩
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
  have ha (g : G) (hg : g • c = c) : g = 1 := hu g ((stab g).mp hg)
  refine ⟨hm, hm', ?_⟩
  refine unramified_in_chart (n := n) G p hp c (a.trans d) ha (v.trans dc) ?_
  rw [baseMap_eq_pull]
  exact (pull_iff f hU (hU.preimage f) y hy d dc (RingHom.id O)).mpr hc.pull

end Liu1912.CurveScheme
