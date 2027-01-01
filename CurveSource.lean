module

public import CurveModel
public import CurveFormal

/-! Source comparison without presupposing the local fields, Weil presentation,
or the coordinate system of the quotient. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open Curve Quadratic LocalFactors CompletedFibre TensorProduct
open scoped Pointwise

variable (G : Type) [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]
  [MulSemiringAction G B] [SMulCommClass G A B]
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [Finite G] [IsGaloisGroup G A B] (p : Ideal A) (c : p.primesOver B)
  (b : Branch T) (s : G)
  (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hs : ∀ i, s • i = b.s i)
  (dc : discAt c ≃+* O)

local notation "D" => (invariant G A B (Fin n))
local notation "Y" => p.primesOver D

def onFormalFibre (dc : discAt c ≃+* O) (j : Fin n) (a : ∀ y : Y, discAt y) : L :=
  (dc (FormalMap.pull (projection G j).toRingHom (p := (image G p (c, j)).val)
    (q := c.val) le_rfl (a (image G p (c, j)))) : L)

/-- Use the universal unit over the original generic algebra K ⊗ D.
All presentations give the same formulas. -/
def RamifiedAt [Algebra A K] (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s)
    (hs : ∀ i, s • i = b.s i) (dc : discAt c ≃+* O) : Prop :=
  (∃ (R : Type) (_ : CommRing R) (_ : Algebra K R), Nonempty (Weil R (K ⊗[A] D))) ∧
  ∃ (M : Model p K D) (π : Fin n → (∀ y, M.F y) →ₐ[K] L),
    (∀ j f, π j (M.e (1 ⊗ₜ[A] f)) = CompletedOrder.affine c.val dc (projection G j f)) ∧
    (∀ j a, π j (M.regular a) = onFormalFibre G p c dc j a) ∧
    ∀ (R : Type) [CommRing R] [Algebra K R] (W : Weil R (K ⊗[A] D)), ∃ S : Source b R,
      (∀ j, S.split (mon _ (FreeAbelianGroup.of j)) =
        (W.coordinate ((π j).comp M.e.toAlgHom)).val) ∧
      (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
        (if b.s j = j then 2 else 1) *
        (M.v (image G p (c, j))).val (LocalFactors.component (M.units (W.points q))
          (image G p (c, j)))) ∧
      (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
        b.pullOrder (divisorOn M.v (labels G p c b s h hs) (M.units (W.points q))) j) ∧
      Function.Surjective (fun q => divisorOn M.v (labels G p c b s h hs) (M.units (W.points q)))

/-- The unramified case evaluates the point functor over the base L. -/
def UnramifiedAt [Algebra A L]
    (dc : discAt c ≃+* O) : Prop :=
  ∃ (M : Model p L D) (π : Fin n → (∀ y, M.F y) →ₐ[L] L),
    (∀ j f, π j (M.e (1 ⊗ₜ[A] f)) = CompletedOrder.affine c.val dc (projection G j f)) ∧
    (∀ j a, π j (M.regular a) = onFormalFibre G p c dc j a) ∧
    let P := fun (a : (L ⊗[A] D)ˣ) (j : Fin n) =>
      Additive.ofMul (Units.map (π j).toRingHom.toMonoidHom (M.units a))
    Function.Bijective P ∧
    ∀ a j, ord (P a j) = (M.v (image G p (c, j))).val
      (LocalFactors.component (M.units a) (image G p (c, j)))

attribute [local instance] CompletedFibre.fibreAlgebra
attribute [local instance] Curve.LocalField.field Curve.LocalField.fromDisc Curve.LocalField.fromBase
  Curve.LocalField.fromGeneric Curve.LocalField.fraction Curve.LocalField.discTower
  Curve.LocalField.genericTower Curve.LocalField.normal Curve.LocalField.algebraic

variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
  [Module.IsTorsionFree A B] [p.IsMaximal] [Fact (p ≠ 0)] (d : AdicCompletion p A ≃+* O)

section
variable [IsDedekindDomain (invariant G A B (Fin n))] [Module.Finite A (invariant G A B (Fin n))]
  [Algebra.FiniteType ℂ (invariant G A B (Fin n))]
  [Algebra A K] [Algebra A L] [IsScalarTower A K L] [Algebra (AdicCompletion p A) K]
  [IsFractionRing (AdicCompletion p A) K] [IsScalarTower A (AdicCompletion p A) K]

set_option maxHeartbeats 700000 in
theorem ramified_model (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s)
    (hs : ∀ i, s • i = b.s i) (hd : baseDisc.comp d.toRingHom = algebraMap (AdicCompletion p A) K)
    (hc : ∀ a : A, CompletedOrder.affine c.val dc (algebraMap A B a) = algebraMap A L a) :
    RamifiedAt G p c b s h hs dc := by
  have hm : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  have := IsHausdorff.of_isDomain c.val hm.ne_top
  have : IsDomain (AdicCompletion p A) := d.injective.isDomain d.toRingHom
  obtain ⟨dy, hy⟩ := all_charts p D
  let M := Curve.model p d K dy hy
  let κ := upstairsMap p c dc hc
  let _ : ∀ y, Algebra K (families p d K dy y) := fun y => (fibres p y K d (dy y)).fromGeneric
  let _ : ∀ y, Algebra (AdicCompletion p A) (families p d K dy y) :=
    fun y => (fibres p y K d (dy y)).fromBase
  have kt : ∀ y, IsScalarTower (AdicCompletion p A) K (families p d K dy y) :=
    fun y => (fibres p y K d (dy y)).genericTower
  refine ⟨CurveWeil.exists_weil _, M, puncture G p M.e κ, ?_, ?_, ?_⟩
  · intro j f
    rw [puncture_pure, show (1 : K).val = 1 from rfl, one_mul]
    rfl
  · exact @CurveFormal.ramified G _ A B _ _ _ _ _ _ _ n _ p _ _ c _ _ _ _ _
      (families p d K dy) _ _ _ _ _ d dc hc _ _ _ _ _ _ kt _ hd
  · intro R _ _ W
    obtain ⟨S, hS, h1, h2, h3⟩ := @completed_ramified G _ A B _ _ _ _ _ _ _
      n r _ k T _ p _ _ _ _ c _ _ _ _ _ _ (families p d K dy) _ _ _ _ _ _
      d dc dy hc b s h hs _ _ _ _ _ _ _ _ kt _ hd R _ _ (CurveWeil.transport W M.e)
    have point (q : R →ₐ[K] K) :
        M.units (W.points q) = (CurveWeil.transport W M.e).points q :=
      (CurveWeil.transport_points W M.e q).symm
    refine ⟨S, fun j => ?_, ?_, ?_, ?_⟩
    · rw [← CurveWeil.transport_coordinate W M.e]
      exact hS j
    · intro q j
      rw [point]
      exact h1 q j
    · intro q j
      rw [point]
      exact h2 q j
    · intro x
      obtain ⟨q, hq⟩ := h3 x
      exact ⟨q, (congrArg (divisorOn M.v (labels G p c b s h hs)) (point q)).trans hq⟩
end

section
variable [IsDedekindDomain (invariant G A B (Fin n))] [Module.Finite A (invariant G A B (Fin n))]
  [Algebra.FiniteType ℂ (invariant G A B (Fin n))]
  [Algebra A L] [Algebra (AdicCompletion p A) L]
  [IsFractionRing (AdicCompletion p A) L] [IsScalarTower A (AdicCompletion p A) L]

omit [NeZero n] [IsDedekindDomain B] in
set_option maxHeartbeats 700000 in
theorem unramified_model (h₀ : ∀ g : G, g • c = c → g = 1)
    (hd : (HahnSeries.ofPowerSeries ℤ ℂ).comp d.toRingHom = algebraMap (AdicCompletion p A) L)
    (hc : ∀ a : A, CompletedOrder.affine c.val dc (algebraMap A B a) = algebraMap A L a) :
    UnramifiedAt (n := n) G p c dc := by
  classical
  have hm : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  have : IsDomain (AdicCompletion p A) := d.injective.isDomain d.toRingHom
  obtain ⟨dy, hy⟩ := all_charts p D
  let M := Curve.model p d L dy hy
  let κ := upstairsMap p c dc hc
  let π := UnramifiedSource.puncture G p M.e κ
  have lt : ∀ y, IsScalarTower (AdicCompletion p A) L (families p d L dy y) :=
    fun y => (fibres p y L d (dy y)).genericTower
  obtain ⟨h1, h2⟩ := @completed_unramified G _ A B _ _ _ _ _ _ _ n _ p _ _ _ _ c _ _ _ _ _ _
    (families p d L dy) _ _ _ _ _ _ d dc dy hc _ _ _ _ lt _ h₀ hd
  let P := fun (a : (L ⊗[A] D)ˣ) (j : Fin n) =>
    Additive.ofMul (Units.map (π j).toRingHom.toMonoidHom (M.units a))
  let e := M.units.trans Nonbranch.points.symm
  have he (a) : Nonbranch.points (e a) = M.units a := MulEquiv.apply_symm_apply _ _
  have heq (a) : P a = UnramifiedSource.project G p M.e κ (e a) := by
    funext j
    apply Additive.ext
    apply Units.ext
    change π j (M.units a).val = Nonbranch.projection (π j) (e a).val
    rw [Nonbranch.evaluation, he]
  refine ⟨M, π, ?_, ?_, ?_, ?_⟩
  · intro j f
    dsimp only [π]
    rw [UnramifiedSource.puncture_pure, one_mul]
    rfl
  · exact @CurveFormal.unramified G _ A B _ _ _ _ _ _ _ n _ p _ _ c _ _ _ _ _
      (families p d L dy) _ _ _ _ _ d dc hc _ _ _ _ lt _ hd
  · change Function.Bijective P
    rw [funext heq]
    exact h1.comp e.bijective
  · intro a j
    change ord (P a j) = _
    rw [heq]
    have H := h2 (e a) j
    rw [divisor_coeff] at H
    simp only [← UnramifiedSource.labels_apply G p c h₀, Equiv.apply_eq_iff_eq] at H
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Nonbranch.div, coeff] at H
    rw [← he a]
    exact H
end

end Liu1912.Fibre.Affine
