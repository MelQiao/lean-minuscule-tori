module

public import ArrowRealized

/-! The same geometric germ maps to the same divisor and the same
stabilizer class when the field expansion, point, or sign changes.
No common overfield of the two character-testing fields is needed. -/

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
  {y : Y} (v : completedAt y ≃+* O)
  {D : Type} [Field D] [Algebra X.functionField D] [Algebra D L]
  {Ω : Type} [Field Ω] [Algebra D Ω] (Bv : ValuationSubring Ω)

variable {z : Y} (w : completedAt z ≃+* O)
  {D' : Type} [Field D'] [Algebra X.functionField D'] [Algebra D' L]
  {Ω' : Type} [Field Ω'] [Algebra D' Ω'] (Bw : ValuationSubring Ω')
  {x : X} (hy : f y = x) (hz : f z = x) (g : GroupOf η) (hg : (ρ g).asIso.hom y = z)

theorem realizes_unique {ψ ψ' : FibreDiv η c h ρ f hf y →+ C.Q D Bv}
    (first : Realizes η c h he ρ f hf C W μ v Bv ψ)
    (second : Realizes η c h he ρ f hf C W μ v Bv ψ') : ψ = ψ' := by
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull l₀).toAlgebra
  have := toBase_finite ρ f hf (Fin n)
  have := CurveFibre.finite_support l₀ (x := f y)
  obtain ⟨_, _, P₀, gen, sep, w₀, hψ⟩ := first
  obtain ⟨_, _, Q₀, gen', _, w₁, hψ'⟩ := second
  have heq := generic_unique f ρ hf y P₀ Q₀ gen gen' (fun _ _ => sep)
  subst Q₀
  apply AddMonoidHom.ext
  intro d
  obtain ⟨q, rfl⟩ := representatives W P₀.e w₀ d
  exact (hψ q).trans (independent W μ C Bv P₀.e w₁ hψ' w₀ q).symm

theorem transport (α : D ≃ₐ[X.functionField] D')
    (above : ∀ a, algebraMap D' L (α a) =
      discLift (changeAbove (ρ g).asIso hg v w) (algebraMap D L a))
    {ψ : FibreDiv η c h ρ f hf y →+ C.Q D Bv} {ψ' : FibreDiv η c h ρ f hf z →+ C.Q D' Bw}
    (first : Realizes η c h he ρ f hf C W μ v Bv ψ)
    (second : Realizes η c h he ρ f hf C W μ w Bw ψ') :
    letI := labelAction η c h
    Compatible C α Bv Bw (moveDiv l₀ (hy.trans hz.symm)) ψ ψ' := by
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull l₀).toAlgebra
  have := toBase_finite ρ f hf (Fin n)
  have := CurveFibre.finite_support l₀ (x := f y)
  have := CurveFibre.finite_support l₀ (x := f z)
  obtain ⟨onto, ker, P₀, gen, _, w₀, hψ⟩ := first
  obtain ⟨_, ker', Q₀, gen', sep, w₁, hψ'⟩ := second
  refine descend_change μ C α Bv Bw _ ψ ψ' _ (representatives W P₀.e w₀) onto hψ ?_ ?_
  · intro q
    let q' := α.toAlgHom.comp q
    have he := same_global_evaluation g hg P₀ Q₀ gen gen' q q' (fun a => above (q a))
    have eq := same_germ P₀ Q₀ hy hz g hg sep (weilUnit W q).val (weilUnit W q').val
      (fun j => he j W.universal.val)
    rw [same_orders l₀ hy hz P₀.e Q₀.e w₀ w₁ (weilUnit W q) (weilUnit W q') eq]
    exact hψ' q'
  · rw [ker, ker']
    exact move_rel η c h ρ f hf _ g hg

end Liu1912.Cartan.Based.Xmin
