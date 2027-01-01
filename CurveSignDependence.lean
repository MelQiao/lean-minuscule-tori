module

public import CurveAnySign

/-! A fixed deck element determines the change of sign. Even at a
single point the factor cannot be independent of the chosen element. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic Curve CurveSpec CurveQuotient CurveGlobal CurveFibre
open scoped TensorProduct Pointwise
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] [Smooth (f ≫ π)]
  (hdim : topologicalKrullDim X = 1)
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  {V : Scheme.{0}} [Nonempty V] {U : X.Opens} (p : V ⟶ U.toScheme)
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : i ≫ f = p ≫ U.ι)
  (τ : G →* Aut V) (hiτ : ∀ a, i ≫ (ρ a).asIso.hom = (τ a).asIso.hom ≫ i)
  (reg : RegularPart f ρ U)
  {x : X} (closed : IsClosed {x}) (hn : x ∉ U)
  {simple : Fin r → G}
  (H : ∀ t, Irreducible t → FixedBase.ForParameter π f ρ hf p i τ T simple x t)

include H closed hn hi hiτ hdim reg in
theorem compare_squares (y z : Y) (hy : f y = x) (hz : f z = x)
    {t t' : completedAt x} (ht : Irreducible t) (ht' : Irreducible t')
    (u : completedAt y) (v : completedAt z)
    (hu : completedPull f hy t = u ^ 2) (hv : completedPull f hz t' = v ^ 2) :
    (∃ g, (ρ g).asIso.hom y = z) ∧
      ∀ g (hg : (ρ g).asIso.hom y = z),
        ∃! a, ChangeUnit f hy (ρ g).asIso.hom hg u v a ∧ t' = t * a ^ 2 := by
  refine ⟨same_fibre ρ f hf π hdim reg.affine_orbit z y (hy.trans hz.symm), ?_⟩
  intro g hg
  obtain ⟨d, ⟨_, _, src⟩, _⟩ := FixedBase.ForParameter.every_square π f hdim ρ hf p i hi τ hiτ
    (H _ ht) reg closed hn
  obtain ⟨s, ⟨_, _, h, b, hb, all⟩, _⟩ := (src y hy).2
  obtain ⟨_, _, _, dc, ⟨C, _⟩, _⟩ := all u hu
  have pull : ∀ a, dc (completedPull f hy a) = discBaseChange (d a) := by
    subst x
    rw [completedPull_rfl]
    exact C.pull
  exact transport_square f hy hz _ hg (hf g) pull ht ht' hu hv

include H closed hn hi hiτ hdim reg in
theorem no_deck_independence (y : Y) (hy : f y = x)
    {t : completedAt x} (ht : Irreducible t) (u : completedAt y)
    (hu : completedPull f hy t = u ^ 2) :
    ¬ ∃ a, ∀ g (hg : (ρ g).asIso.hom y = y),
      ChangeUnit f hy (ρ g).asIso.hom hg u u a := by
  obtain ⟨_, ⟨_, _, src⟩, _⟩ := FixedBase.ForParameter.every_square π f hdim ρ hf p i hi τ hiτ
    (H _ ht) reg closed hn
  obtain ⟨s, ⟨_, _, h, _, _, all⟩, _⟩ := (src y hy).2
  obtain ⟨_, ne, neg, _⟩ := all u hu
  rintro ⟨a, ha⟩
  have h1 : (ρ 1).asIso.hom y = y := (h 1).mpr (.inl rfl)
  have e := (ha 1 h1).2.trans (ha s ((h s).mpr (.inr rfl))).2.symm
  rw [neg] at e
  have aux : ∀ m : Y ⟶ Y, m = 𝟙 Y → ∀ hm : m y = y, completedPull m hm u = u := by
    rintro m rfl _
    exact completed_id y u
  exact ne ((aux _ (by rw [map_one]; rfl) h1).symm.trans e)

end Liu1912.CurveScheme

