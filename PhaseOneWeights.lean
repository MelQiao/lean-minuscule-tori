module

public import PhaseOne
public import CurveIntegralOrders

/-! The source comparison for the integral minuscule labels of the
given root pairing, with the full semidirect product acting. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {m : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r m}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (hl : T.LocalData)
  (he : ∃ δ : Δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
  [Finite (GroupOf η)] {X Y V : Scheme.{0}}
  {f : Y ⟶ X} {ρ : GroupOf η →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U) (π : X ⟶ Spec (.of ℂ))
  [Smooth π] [IsProper π] [ConnectedSpace X] [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Nonempty V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) (hc : i ≫ f = p ≫ U.ι)
  (τ : GroupOf η →* Aut V) (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (branch : ∀ y : Y, IsClosed {f y} → f y ∉ U → ∃ α : R, ExactInertia ρ y (mirror (embed η) α))

include hl hi hc hτ branch in
/-- Lemma 19.4(2) supplies only the stabilizer at a branch point.
The comparison uses the very same quotient as the integral labels,
up to the unique isomorphism preserving all their projections. -/
theorem phase_one :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := labelAction η c h
    letI := transitive η c h he
    letI := natural η
    letI := Finite.of_equiv (Fin n) (integralLabels c h)
    (∃! z : quotient ρ f hf (Integral P) ≅ quotient ρ f hf (Fin n),
      z.hom ≫ toBase ρ f hf (Fin n) = toBase ρ f hf (Integral P) ∧
        ∀ w, label ρ f hf w ≫ z.hom = relabel ρ f hf (integralLabels c h) w) ∧
    SourceComparison π p i τ hf (walls (embed η) B ι) T := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  let _ := labelAction η c h
  have := transitive η c h he
  refine ⟨(integral_quotient η c h ρ f hf).2,
    reg.phase_one π hdim hdimY p i hi hc τ hτ hf hl _ (acts η c h) ?_⟩
  intro y hy hu
  obtain ⟨α, hα⟩ := branch y hy hu
  exact ⟨_, reflection (embed η) B ι α, hα⟩

end Liu1912.Cartan.Based.Xmin
