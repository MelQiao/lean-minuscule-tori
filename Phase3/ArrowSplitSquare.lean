module

public import ArrowOrdinary
public import ArrowSquare
public import TargetCharts

/-! Ordinary place. The isomorphism on Q is defined in Phase 2
by reading orders, and the one on divisors by the actual labelling. -/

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

theorem sum_coeff {n : ℕ} (a : Words (Fin n)) :
    a = ∑ j, toFinsupp a j • of j := by
  refine (eq_sum_support_coeff_smul_of a).trans (Finset.sum_subset (Finset.subset_univ _) ?_)
  intro j _ hj
  exact (congrArg (· • of j) ((notMem_support_iff j a).mp hj)).trans (zero_smul _ _)

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
  {F H E S A : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [HopfAlgebra F A] [IsCocomm F A]
  (W : Model F S E) (e : AddMonoidAlgebra H (P.rootSpan ℤ) ≃ₐc[H] H ⊗[F] A)
  (u : Fin n → E →ₐ[F] H) (μ : A →ₐ[F] S) (hμ : Over W e u (labelled c h) μ)
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V)
  [Algebra F L] (v : H →ₐ[F] L)
variable {X Y : Scheme.{0}} {Γ : Type} [Group Γ] [Finite Γ] {ρ : Γ →* Aut Y}
  {g : Y ⟶ X} [IsAffineHom g] {hg : ∀ γ, (ρ γ).asIso.hom ≫ g = g}
  [MulAction Γ (Fin n)] {y : Y} {dc : completedAt y ≃+* O}
  {π : X ⟶ Spec (.of ℂ)} {d : completedAt (g y) ≃+* O}
  (O₀ : Ordinary ρ g hg (Fin n) y π d dc)
  (D₀ : Presentation ρ g hg (Fin n) y dc L (L ⊗[F] E))
  (hs : ∀ j a z, D₀.σ j (a ⊗ₜ[F] z) = algebraMap L L a * v (u j z))
  [Finite (CurveFibre.Points (toBase ρ g hg (Fin n)) (g y))]
  (w : ∀ z : CurveFibre.Points (toBase ρ g hg (Fin n)) (g y), completedAt z.val ≃+* O)
  {Ω : Type} [Field Ω] [Algebra L Ω] (Bv : ValuationSubring Ω) (hB : Dominates Bv)

local notation "iD" => (AddEquiv.symm (equivOfEquiv (Ordinary.points O₀)))
local notation "iQ" => (AddEquiv.trans (ordinaryAt c h spanP C Bv hB (specialize v e))
  (AddEquiv.symm (ordinaryQuotient c h spanP)))

omit [NeZero n] in
theorem split_divisor (q : S →ₐ[F] L) :
    iD (valuation D₀.e w (weilUnit W q)) = ∑ j, ord (factor W D₀.σ q j) • of j := by
  refine (sum_coeff _).trans (Finset.sum_congr rfl ?_)
  intro j _
  rw [reindex_coeff]
  exact congrArg (· • of j) (D₀.ordinary_order w O₀ (weilUnit W q) j).symm

include hμ hs in
theorem split_square (q : S →ₐ[F] L) :
    iQ (C.classOf L Bv (image μ C q)) =
      Unramified.psi disc T (iD (valuation D₀.e w (weilUnit W q))) := by
  rw [split_divisor W O₀ D₀ w]
  change _ = Unramified.psi disc T (∑ j, disc.ord (factor W D₀.σ q j) • of j)
  rw [Unramified.descent]
  apply (ordinaryQuotient c h spanP).injective
  rw [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  rw [ordinaryQuotient_order, ordinary_class, ordinary_product W e u (labelled c h) μ hμ v
    D₀.σ hs (rootCharacters c h spanP) (fun j x => (character_pairing c h spanP x j).symm) C]

include hμ hs in
theorem ordinary_compare (law : GroupLaw W μ) (split : Function.Bijective (sheets u))
    {s : Fin n → Fin n} (frame : Frame T s) :
    Compared W μ C Bv D₀.e w iD (iQ) (Unramified.psi disc T)
      (T.data.rel.map (CurveQuotient.divisor ρ g hg y rfl)) := by
  refine compare W μ C Bv D₀.e w _ _ _ _ law
    (regular_units W e u _ μ hμ C v Bv hB D₀ hs)
    (ordinary_onto W e u _ μ hμ v D₀.σ hs (rootCharacters c h spanP)
      (fun j x => (character_pairing c h spanP x j).symm) C split frame)
    (split_square c h spanP W e u μ hμ C v O₀ D₀ hs w Bv hB) ?_
  apply kernel_transport _ _ _ _ (AddMonoidHom.id _) O₀.divisors
  rw [Unramified.kernel, AddSubgroup.map_id]

end Liu1912.Arrow
