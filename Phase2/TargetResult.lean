module

public import TargetOrdinaryAt

/-! Quotient comparisons characterized by their readings on the
original stabilizer. They do not require a map from the source torus. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Target Quadratic Branch Coalgebra
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
  {F G A V E : Type} [Field F] [CommRing G] [HopfAlgebra F G]
  [CommRing A] [HopfAlgebra F A] [IsCocomm F A] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) [Field E] [Algebra F E] [Algebra F L]
  (J : C.Normalization E (P.rootSpan ℤ)) (v : E →ₐ[F] L)

local notation "e₀" => (specialize v J.split)

/-- The label uses the actual cocharacter, evaluated on a parameter.
The input z can be any Laurent unit of order one. -/
def OrdinaryTarget : Prop :=
  ∀ {Ω : Type} [Field Ω] [Algebra L Ω] (W : ValuationSubring Ω), Dominates W →
    ∃! d : C.Q L W ≃+ Lattice P,
      (∀ p x, d (C.classOf L W p) x =
        ord (ordinary (A := L ⊗[F] A) e₀ (C.rational L p) x)) ∧
      ∀ (j : Fin n) (z : U), ord z = 1 →
        d (C.classOf L W (axisAt C e₀ (integralLabels c h j).val z)) =
          (integralLabels c h j).val

include spanP in
theorem ordinary_target : OrdinaryTarget c h C J v := by
  intro Ω _ _ W hW
  refine ⟨ordinaryAt c h spanP C W hW e₀,
    ⟨ordinary_class c h spanP C W hW e₀, ordinary_letter c h spanP C W hW e₀⟩, ?_⟩
  intro d hd
  apply AddEquiv.ext
  intro z
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective (C.neutral L W) z
  exact LinearMap.ext fun x => (hd.1 p x).trans (ordinary_class c h spanP C W hW e₀ p x).symm

variable [Algebra F K] [IsScalarTower F K L] (b : Branch T)

local notation "e₁" => (branchSplit J.split v (rootCharacters c h spanP))

/-- The Galois action and the map out of the geometric quotient are
conclusions. All representatives are compared before and after reduction. -/
def BranchTarget : Prop :=
  ∃ ha : ∀ χ, tau (K ⊗[F] A) (e₁ (mon _ χ)) = e₁ (mon _ (b.act χ)),
    let R := ramified (A := K ⊗[F] A) e₁ ha
    (∀ p χ, ((R.identify (C.rational K p)).val χ).toMul.val =
      Quadratic.extend (points K _ (C.rational K p)) (e₁ (mon _ χ))) ∧
    ∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω]
      [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
      (W : ValuationSubring Ω), Dominates W →
      ∃! d : C.Q K W ≃+ b.Q disc, ∀ p,
        d (C.classOf K W p) = b.reduce disc (R.identify (C.rational K p))

theorem branch_target (ha : ∀ χ, tau (K ⊗[F] A) (e₁ (mon _ χ)) = e₁ (mon _ (b.act χ))) :
    BranchTarget c h spanP C J v b := by
  refine ⟨ha, fun p χ => branch_read (A := K ⊗[F] A) e₁ ha (C.rational K p) χ, ?_⟩
  intro Ω _ _ _ _ W hW
  refine ⟨C.ramifiedAt W hW e₁ ha, C.ramified_class W hW e₁ ha, ?_⟩
  intro d hd
  apply AddEquiv.ext
  intro z
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective (C.neutral K W) z
  exact (hd p).trans (C.ramified_class W hW e₁ ha p).symm

end Liu1912.Cartan.Based.Xmin
