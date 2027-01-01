module

public import ArrowGeometric
public import CurveValues

/-! The geometric ψ on the divisor group of the actual fibre.
Only the actual group morphism and its behaviour on regular units
enter the construction. No characters, weights or model ψ are needed. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal CurveFibre
open Target CurveWeilBase WithConv Coalgebra Quadratic
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

attribute [local instance 80] groupOver

variable {F E S A : Type} [Field F] [CommRing E] [Algebra F E]
  [CommRing S] [Algebra F S] [CommRing A] [HopfAlgebra F A] [IsCocomm F A]
  (W : Model F S E) (μ : A →ₐ[F] S)
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) {D : Type} [Field D] [Algebra F D]
  {Ω : Type} [Field Ω] [Algebra D Ω] (B : ValuationSubring Ω)
variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X} [Finite (CurveFibre.Points l x)]
  (P : D ⊗[F] E ≃+* Meromorphic l x)
  (w : ∀ z : CurveFibre.Points l x, completedAt z.val ≃+* O)

local notation "Div" => Words (CurveFibre.Points l x)
local notation "dof" => fun q : S →ₐ[F] D => valuation P w (weilUnit W q)

def Induced (ψ : Div →+ C.Q D B) : Prop :=
  ∀ q : S →ₐ[F] D, ψ (valuation P w (weilUnit W q)) = C.classOf D B (image μ C q)

def UnitsIntoNeutral : Prop :=
  ∀ (q : S →ₐ[F] D) (a : (Functions l x)ˣ),
    regular l x a.val = P (weilUnit W q).val → image μ C q ∈ C.neutral D B

theorem representatives : Function.Surjective (dof) :=
  (valuation_onto P w).comp (weilUnit_bijective W).2

theorem unique_descent (law : GroupLaw W μ) (units : UnitsIntoNeutral W μ C B P) :
    ∃! ψ, Induced W μ C B P w ψ := by
  let α := Units.mapEquiv (Algebra.TensorProduct.comm F E D).toMulEquiv
  let d : Additive (E ⊗[F] D)ˣ →+ Div :=
    AddMonoidHom.mk' (fun a => valuation P w (α a.toMul)) (by
      intro a b
      rw [toMul_add, map_mul, valuation_mul])
  let m := MonoidHom.toAdditive (onUnits W μ D law)
  let g := (C.classOf D B).comp ((MulEquiv.toAdditive (C.includePoint D)).toAddMonoidHom.comp m)
  let p (q : S →ₐ[F] D) := Additive.ofMul (CurveWeilBase.push F q W.universal)
  have hd (q) : d (p q) = valuation P w (weilUnit W q) := rfl
  have hg (q) : g (p q) = C.classOf D B (image μ C q) := by
    change C.classOf D B (Additive.ofMul (C.includePoint D
      (onUnits W μ D law (CurveWeilBase.push F q W.universal)))) = _
    rw [onUnits_point]
    rfl
  have onto : Function.Surjective d := by
    intro a
    obtain ⟨q, hq⟩ := representatives W P w a
    exact ⟨p q, (hd q).trans hq⟩
  have le : d.ker ≤ g.ker := by
    intro z hz
    obtain ⟨q, hq⟩ := (W.represents D).2 z.toMul
    have he : p q = z := Additive.ext hq
    rw [← he, AddMonoidHom.mem_ker, hd, valuation_zero] at hz
    obtain ⟨a, ha⟩ := hz
    rw [← he, AddMonoidHom.mem_ker, hg, Centralizer.classOf, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact units q a ha
  let ψ := AddMonoidHom.liftOfSurjective d onto ⟨g, le⟩
  have hψ : Induced W μ C B P w ψ := by
    intro q
    rw [← hd, ← hg]
    exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨ψ, hψ, ?_⟩
  intro ψ' hψ'
  apply AddMonoidHom.ext
  intro a
  obtain ⟨q, rfl⟩ := representatives W P w a
  exact (hψ' q).trans (hψ q).symm

variable {ψ : Words (CurveFibre.Points l x) →+ C.Q D B}
  (hψ : Induced W μ C B P w ψ)

include hψ in
theorem independent (w' : ∀ z : CurveFibre.Points l x, completedAt z.val ≃+* O) :
    Induced W μ C B P w' ψ := by
  intro q
  rw [← valuation_independent P w w']
  exact hψ q

include hψ in
theorem same_class (p q : S →ₐ[F] D)
    (same : valuation P w (weilUnit W p) = valuation P w (weilUnit W q)) :
    C.classOf D B (image μ C p) = C.classOf D B (image μ C q) := by
  rw [← hψ p, ← hψ q, same]

include hψ in
theorem onto_divisors (onto : Function.Surjective (fun q : S →ₐ[F] D => image μ C q)) :
    Function.Surjective ψ := by
  intro a
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective (C.neutral D B) a
  obtain ⟨q, rfl⟩ := onto p
  exact ⟨_, hψ q⟩

end Liu1912.Arrow
