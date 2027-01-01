module

public import ArrowInduced

/-! Freeze only the Weil functor. Two representing algebras give
the same image on the same tensor unit, already before quotienting. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal CurveFibre
open Target CurveWeilBase WithConv Coalgebra Quadratic
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F H E S A M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup M]
  (W : Model F S E)
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)
  [IsCocomm F A] {n : ℕ} (u : Fin n → E →ₐ[F] H) (f : Fin n → M →+ ℤ)
  (μ : A →ₐ[F] S) (hμ : Over W e u f μ)
  {S' : Type} [CommRing S'] [Algebra F S'] (W' : Model F S' E) (μ' : A →ₐ[F] S')
  (hμ' : Over W' e u f μ')

include hμ hμ' in
theorem same_unit {D : Type} [CommRing D] [Algebra F D] (p : S →ₐ[F] D) (p' : S' →ₐ[F] D)
    (hp : push F p W.universal = push F p' W'.universal) : p.comp μ = p'.comp μ' := by
  let k : D →ₐ[F] H ⊗[F] D := Algebra.TensorProduct.includeRight
  have same : push F (k.comp p) W.universal = push F (k.comp p') W'.universal := by
    apply Units.ext
    change change F E (k.comp p) W.universal.val = change F E (k.comp p') W'.universal.val
    rw [change, change, Algebra.TensorProduct.map_id_comp, Algebra.TensorProduct.map_id_comp]
    exact congrArg (change F E k) (congrArg Units.val hp)
  have eq : toConv ((k.comp p).comp μ) = toConv ((k.comp p').comp μ') := by
    apply readings_ext e
    intro x
    rw [test_monomial W e u f μ hμ, test_monomial W' e u f μ' hμ', same]
  apply AlgHom.ext
  intro a
  exact one_injective F H D (congrArg (fun z => z.ofConv a) eq)

variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) {D : Type} [Field D] [Algebra F D]
  {Ω : Type} [Field Ω] [Algebra D Ω] (B : ValuationSubring Ω)
variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X} [Finite (CurveFibre.Points l x)]
  (P : D ⊗[F] E ≃+* Meromorphic l x)
  (w : ∀ z : CurveFibre.Points l x, completedAt z.val ≃+* O)

include hμ hμ' in
theorem same_map (w' : ∀ z : CurveFibre.Points l x, completedAt z.val ≃+* O)
    (ψ ψ' : Words (CurveFibre.Points l x) →+ C.Q D B)
    (h : Induced W μ C B P w ψ) (h' : Induced W' μ' C B P w' ψ') : ψ = ψ' := by
  apply AddMonoidHom.ext
  intro d
  obtain ⟨q, rfl⟩ := representatives W P w d
  obtain ⟨q', hq⟩ := (W'.represents D).2 (push F q W.universal)
  have hw : weilUnit W q = weilUnit W' q' := congrArg
    (Units.mapEquiv (Algebra.TensorProduct.comm F E D).toMulEquiv) hq.symm
  change ψ (valuation P w (weilUnit W q)) = ψ' (valuation P w (weilUnit W q))
  rw [h, hw, valuation_independent P w w', h', image, image,
    same_unit W e u f μ hμ W' μ' hμ' q q' hq.symm]

end Liu1912.Arrow
