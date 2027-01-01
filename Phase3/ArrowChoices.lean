module

public import ArrowAligned

/-! Use the two local conclusions to compare every allowed
choice at x, including the two signs, different upper points, and
different dominating valuations. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase Curve
open CurveFibre
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked)
  (he : ∃ δ : Δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
  [Finite (GroupOf η)] {X Y : Scheme.{0}}
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (ρ : GroupOf η →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)
local notation "Z₀" => (quotient ρ f hf (Fin n))
local notation "l₀" => (toBase ρ f hf (Fin n))
local notation "E₀" => (Scheme.functionField Z₀)
variable {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  {S : Type} [CommRing S] [Algebra X.functionField S]
  (W : WeilModel η c h he ρ f hf S) (μ : A →ₐ[X.functionField] S)
  (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (U : X.Opens) (x : X)

def ChoiceLaw : Prop :=
  letI := LocallyOfFiniteType.isLocallyNoetherian π
  letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  ∀ (y : Y) (hy : f y = x) (z : Y) (hz : f z = x),
    (∃ g, (ρ g).asIso.hom y = z) ∧
    ∀ (t t' : completedAt x), Irreducible t → Irreducible t' →
      ∀ (d e : completedAt x ≃+* O) (v : completedAt y ≃+* O) (w : completedAt z ≃+* O),
      ComplexDisc π x d → d t = PowerSeries.X → ComplexDisc π x e → e t' = PowerSeries.X →
      ComplexDisc (f ≫ π) y v → ComplexDisc (f ≫ π) z w →
      (x ∈ U → v (completedPull f hy t) = PowerSeries.X →
        w (completedPull f hz t') = PowerSeries.X →
        ∀ {Ω Ω' : Type} [Field Ω] [Algebra L Ω] [Field Ω'] [Algebra L Ω']
          (Bv : ValuationSubring Ω) (Bw : ValuationSubring Ω'), Dominates Bv → Dominates Bw →
          Changes η c h he ρ f hf C W μ hy hz d e v w (RingEquiv.refl L) Bv Bw) ∧
      (x ∉ U → ∀ (u : completedAt y) (u' : completedAt z),
        completedPull f hy t = u ^ 2 → completedPull f hz t' = u' ^ 2 →
        v u = PowerSeries.X → w u' = PowerSeries.X →
        ∀ {Ω Ω' : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω]
          [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
          [Field Ω'] [Algebra L Ω'] [Algebra K Ω']
          [@IsScalarTower K L Ω' Algebra.toSMul Algebra.toSMul Algebra.toSMul]
          (Bv : ValuationSubring Ω) (Bw : ValuationSubring Ω'), Dominates Bv → Dominates Bw →
          Changes η c h he ρ f hf C W μ hy hz d e v w evenField Bv Bw)

variable [Algebra X.functionField Y.functionField]
  (J : C.Normalization Y.functionField (P.rootSpan ℤ)) (spanP : Function.Surjective (value P))

theorem choice_law
    (trans : ∀ y : Y, f y = x → ∀ z : Y, f z = x → ∃ g, (ρ g).asIso.hom y = z)
    (all : ∀ t, Irreducible t → AtParameter η c h he ρ f hf C J W μ spanP π U x t) :
    ChoiceLaw η c h he ρ f hf C W μ π U x := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  intro y hy z hz
  obtain ⟨g, hg⟩ := trans y hy z hz
  refine ⟨⟨g, hg⟩, ?_⟩
  intro t t' ht ht' d e v w hd hd' he₀ he' hv hw
  constructor
  · intro hu h₁ h₂ Ω Ω' _ _ _ _ Bv Bw hB hB'
    obtain ⟨pull, first⟩ := at_split η c h he ρ f hf C J W μ spanP π U x t hy d v
      (all t ht) hd hd' hv hu h₁
    obtain ⟨pull', second⟩ := at_split η c h he ρ f hf C J W μ spanP π U x t' hz e w
      (all t' ht') he₀ he' hw hu h₂
    exact changes η c h he ρ f hf C W μ hy hz d e v w (RingEquiv.refl L) Bv Bw g hg
      (RingHom.id O) (fun _ => rfl) pull pull' (first Bv hB) (second Bw hB')
  · intro hu u u' sq sq' h₁ h₂ Ω Ω' _ _ _ _ _ _ _ _ Bv Bw hB hB'
    obtain ⟨pull, first⟩ := at_branch η c h he ρ f hf C J W μ spanP π U x t hy d v
      (all t ht) hd hd' hv hu u sq h₁
    obtain ⟨pull', second⟩ := at_branch η c h he ρ f hf C J W μ spanP π U x t' hz e w
      (all t' ht') he₀ he' hw hu u' sq' h₂
    exact changes η c h he ρ f hf C W μ hy hz d e v w evenField Bv Bw g hg
      discBaseChange (fun a => (coe_discBaseChange a).symm) pull pull' (first Bv hB) (second Bw hB')

end Liu1912.Cartan.Based.Xmin
