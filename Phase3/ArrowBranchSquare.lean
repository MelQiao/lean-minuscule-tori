module

public import ArrowTransfer
public import ArrowOrder
public import ArrowSquare

/-! Simple branch. The two pullbacks in a moving orbit are kept
distinct until after the image is evaluated. The divisor itself lives
on the unweighted geometric support. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal CurveFibre
open Target CurveWeilBase WithConv Coalgebra Quadratic Branch FreeAbelianGroup
open CurveQuotient Cartan.Based.Xmin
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
  [Algebra F K] [Algebra F L] [IsScalarTower F K L] (v : H →ₐ[F] L)
  [NeZero n] {r : ℕ} {k : ℤ} {T : Table n r k} {b : Branch T}
  (ι : M ≃+ characters T)
  (pair : ∀ j x, f j x = evaluate j (ι x))
  (act : ∀ χ, tau (K ⊗[F] A) (branchSplit e v ι (mon _ χ)) =
    branchSplit e v ι (mon _ (b.act χ)))
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V)
variable {X Y : Scheme.{0}} {Γ : Type} [Group Γ] [Finite Γ] {ρ : Γ →* Aut Y}
  {g : Y ⟶ X} [IsAffineHom g] {hg : ∀ γ, (ρ γ).asIso.hom ≫ g = g}
  [MulAction Γ (Fin n)] {y : Y} {dc : completedAt y ≃+* O}
  {π : X ⟶ Spec (.of ℂ)} {d : completedAt (g y) ≃+* O} {s : Γ}
  (O₀ : Reflected ρ g hg (Fin n) y π d dc s) (hb : ∀ j, s • j = b.s j)
  (D₀ : Presentation ρ g hg (Fin n) y dc K (K ⊗[F] E))
  (hs : ∀ j a z, D₀.σ j (a ⊗ₜ[F] z) = algebraMap K L a * v (u j z))
  [Finite (CurveFibre.Points (toBase ρ g hg (Fin n)) (g y))]
  (w : ∀ z : CurveFibre.Points (toBase ρ g hg (Fin n)) (g y), completedAt z.val ≃+* O)
  (R : Source b (K ⊗[F] S))
  (hR : ∀ j, R.split (mon _ (of j)) = (W.ramified.coordinate (D₀.σ j)).val)
  (gen : ∀ j, Algebra.TensorProduct.cancelBaseChange F K L L S
    (R.split (mon _ (of j))) =
    Algebra.TensorProduct.map ((AlgHom.liftEquiv F K E L).symm (D₀.σ j))
      (AlgHom.id F S) W.universal.val)
  {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω]
  [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
  (Bv : ValuationSubring Ω) (hB : Dominates Bv)

local notation "iD" => (AddEquiv.symm (equivOfEquiv (Reflected.points O₀ b hb)))
local notation "iQ" => (Centralizer.ramifiedAt Bv hB C (branchSplit e v ι) act)

include hR in
theorem branch_square
    (J : Transfer (ramified (A := K ⊗[F] A) (branchSplit e v ι) act) R)
    (hJ : J.phi = Algebra.TensorProduct.map (AlgHom.id K K) μ)
    (q : S →ₐ[F] K) :
    iQ (C.classOf K Bv (image μ C q)) = b.psi disc (iD (valuation D₀.e w (weilUnit W q))) := by
  rw [Centralizer.ramified_class, ← transfer_image e μ v ι R act C J hJ,
    J.product_formula, weilUnit_ramified]
  exact b.descent disc _ _ _ (D₀.pullOrder O₀ hb w W.ramified R hR _)

include hμ pair hs gen hR in
theorem ramified_compare (law : GroupLaw W μ) (simple : ∀ i, Frame T (T.s i)) :
    Compared W μ C Bv D₀.e w iD iQ (b.psi disc)
      (T.data.rel.map (CurveQuotient.divisor ρ g hg y rfl)) := by
  obtain ⟨J, hJ⟩ := gives_transfer W e u f μ hμ v ι pair D₀.σ hs R gen act
  refine compare W μ C Bv D₀.e w _ _ _ _ law
    (regular_units W e u _ μ hμ C v Bv hB D₀ hs)
    (ramified_onto e μ v ι R act C J hJ simple)
    (branch_square W e μ v ι act C O₀ hb D₀ w R hR Bv hB J hJ) ?_
  exact kernel_transport _ _ _ _ _ (O₀.divisors b hb) (b.kernel disc)

end Liu1912.Arrow
