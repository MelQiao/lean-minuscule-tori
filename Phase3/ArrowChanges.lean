module

public import ArrowTransport

/-! Simultaneous changes over one x. The generic algebra is the
same, but its two algebra structures on the Laurent field may differ.
The comparison of quotient classes is induced by pointwise substitution. -/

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
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  {x : X} {y z : Y} (hy : f y = x) (hz : f z = x)
  (d e : completedAt x ≃+* O) (v : completedAt y ≃+* O) (w : completedAt z ≃+* O)
  {D : Type} [Field D] [Algebra D L] (T₀ : L ≃+* D)
  {Ω Ω' : Type} [Field Ω] [Algebra D Ω] [Field Ω'] [Algebra D Ω']
  (Bv : ValuationSubring Ω) (Bw : ValuationSubring Ω')

def Changes : Prop :=
  letI := labelAction η c h
  let α := (T₀.toRingHom.comp (expansion d)).toAlgebra
  let β := (T₀.toRingHom.comp (expansion e)).toAlgebra
  letI := α
  ∃ ψ : FibreDiv η c h ρ f hf y →+ C.Q D Bv, Realizes η c h he ρ f hf C W μ v Bv ψ ∧
    (∀ ψ₀, Realizes η c h he ρ f hf C W μ v Bv ψ₀ → ψ₀ = ψ) ∧
    letI := β
    ∃ ψ' : FibreDiv η c h ρ f hf z →+ C.Q D Bw, Realizes η c h he ρ f hf C W μ w Bw ψ' ∧
      (∀ ψ₀, Realizes η c h he ρ f hf C W μ w Bw ψ₀ → ψ₀ = ψ') ∧
      @Compatible F₀ A _ _ _ _ G V _ _ _ _ C D _ α D _ β (substitution d e T₀)
        Ω Ω' _ _ _ _ Bv Bw _ _ _ _ (moveDiv l₀ (hy.trans hz.symm)) ψ ψ'

theorem changes (g : GroupOf η) (hg : (ρ g).asIso.hom y = z)
    (k₀ : O →+* O) (hT : ∀ a : O, algebraMap D L (T₀ (a : L)) = (k₀ a : L))
    (hv : ∀ a, v (completedPull f hy a) = k₀ (d a))
    (hw : ∀ a, w (completedPull f hz a) = k₀ (e a))
    (first : letI := (T₀.toRingHom.comp (expansion d)).toAlgebra
      ∃ ψ : FibreDiv η c h ρ f hf y →+ C.Q D Bv, Realizes η c h he ρ f hf C W μ v Bv ψ)
    (second : letI := (T₀.toRingHom.comp (expansion e)).toAlgebra
      ∃ ψ' : FibreDiv η c h ρ f hf z →+ C.Q D Bw, Realizes η c h he ρ f hf C W μ w Bw ψ') :
    Changes η c h he ρ f hf C W μ hy hz d e v w T₀ Bv Bw := by
  let α := (T₀.toRingHom.comp (expansion d)).toAlgebra
  let β := (T₀.toRingHom.comp (expansion e)).toAlgebra
  obtain ⟨ψ, hψ⟩ := first
  obtain ⟨ψ', hψ'⟩ := second
  let _ := α
  refine ⟨ψ, hψ, fun _ h₀ => realizes_unique η c h he ρ f hf C W μ v Bv h₀ hψ, ?_⟩
  let _ := β
  refine ⟨ψ', hψ', fun _ h₀ => realizes_unique η c h he ρ f hf C W μ w Bw h₀ hψ', ?_⟩
  exact @transport R M N _ _ _ _ P Δ _ η B n r _ k ι T _ _ _ _ c h he _ X Y _ _ ρ f _ _
    hf G A V _ _ _ _ _ _ _ C S _ _ W μ _ _ y v D _ α _ Ω _ _ Bv z w D _ β _ Ω' _ _ Bw
    x hy hz g hg (substitution d e T₀)
    (substitution_above d e T₀ k₀ hT hy hz (ρ g).asIso hg (hf g) v w hv hw) ψ ψ' hψ hψ'

end Liu1912.Cartan.Based.Xmin
