module

public import AffineSource
public import NonbranchAffine
public import CompletedOrder

/-! Source-side comparison on a finite normal affine model (Liu v3, p. 384).
The input disc charts need not specify the inertia action or the degrees. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open scoped Pointwise
open LocalFactors Quadratic CompletedFibre TensorProduct
attribute [local instance] CompletedFibre.fibreAlgebra

abbrev discAt {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    {p : Ideal A} (y : p.primesOver D) := AdicCompletion y.val D

variable (G : Type) [Group G] {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [CommRing B] [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  (p : Ideal A) [p.IsMaximal] [Fact (p ≠ 0)] [Finite G] [IsGaloisGroup G A B]
  (c : p.primesOver B) [c.val.IsMaximal]
  [IsDedekindDomain (invariant G A B (Fin n))] [Module.Finite A (invariant G A B (Fin n))]
  [Module.IsTorsionFree A (invariant G A B (Fin n))]
  [IsDomain (AdicCompletion p A)] [Algebra A L]
  (F : p.primesOver (invariant G A B (Fin n)) → Type) [∀ y, Field (F y)]
  [∀ y, Algebra (discAt y) (F y)] [∀ y, IsFractionRing (discAt y) (F y)]
  [∀ y, Algebra (AdicCompletion p A) (F y)]
  [∀ y, IsScalarTower (AdicCompletion p A) (discAt y) (F y)]
  [∀ y, IsIntegralClosure (discAt y) (AdicCompletion p A) (F y)]
  (d : AdicCompletion p A ≃+* O) (dc : discAt c ≃+* O)
  (dy : ∀ y : p.primesOver (invariant G A B (Fin n)), discAt y ≃+* O)
  (hc : ∀ a : A, CompletedOrder.affine c.val dc (algebraMap A B a) = algebraMap A L a)

local notation "D" => (invariant G A B (Fin n))
local notation "v" => (fun y => CompletedOrder.normalized (F y) (dy y))

def upstairsMap (hc : ∀ a : A,
    CompletedOrder.affine c.val dc (algebraMap A B a) = algebraMap A L a) : B →ₐ[A] L :=
  { (CompletedOrder.affine c.val dc) with commutes' := hc }

local notation "κ" => (upstairsMap p c dc hc)

section
variable (b : Branch T) (s : G)
  (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hs : ∀ i, s • i = b.s i)
  [Algebra A K] [IsScalarTower A K L] [IsDomain B] [IsHausdorff c.val B]
  [Algebra (AdicCompletion p A) K] [IsFractionRing (AdicCompletion p A) K]
  [IsScalarTower A (AdicCompletion p A) K]
  [∀ y, Algebra K (F y)] [∀ y, IsScalarTower (AdicCompletion p A) K (F y)]
  [∀ y, Algebra.IsAlgebraic K (F y)]
  (hd : baseDisc.comp d.toRingHom = algebraMap (AdicCompletion p A) K)

include h hs hd in
theorem completed_ramified {R : Type} [CommRing R] [Algebra K R] (W : Weil R (∀ y, F y)) :
    ∃ S : Source b R,
      (∀ j, S.split (mon _ (FreeAbelianGroup.of j)) =
        (W.coordinate (puncture G p (punctured p D K F) κ j)).val) ∧
      (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
        (if b.s j = j then 2 else 1) *
        (v (image G p (c, j))).val (LocalFactors.component (W.points q) (image G p (c, j)))) ∧
      (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
        b.pullOrder (divisorOn v (labels G p c b s h hs) (W.points q)) j) ∧
      Function.Surjective (fun q => divisorOn v (labels G p c b s h hs) (W.points q)) := by
  refine ramified_source G p c b s h hs (punctured p D K F) κ v ?_ ?_
    (CompletedOrder.affine_centre c.val dc) (CompletedOrder.affine_injective c.val dc) W
  · intro y
    apply CompletedOrder.integral (F y) (dy y) d.toRingHom
    rw [RingHom.comp_assoc, hd, ← IsScalarTower.algebraMap_eq]
  · intro x y
    have : y.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
    exact punctured_centre p D K F y _ (CompletedOrder.centre y.val (F y) (dy y)) x
end

section
variable [Algebra (AdicCompletion p A) L] [IsFractionRing (AdicCompletion p A) L]
  [IsScalarTower A (AdicCompletion p A) L] [∀ y, Algebra L (F y)]
  [∀ y, IsScalarTower (AdicCompletion p A) L (F y)] [∀ y, Algebra.IsAlgebraic L (F y)]
  (h₀ : ∀ g : G, g • c = c → g = 1)
  (hd : (HahnSeries.ofPowerSeries ℤ ℂ).comp d.toRingHom = algebraMap (AdicCompletion p A) L)

omit [NeZero n] in
include h₀ hd in
open scoped Classical in
theorem completed_unramified :
    Function.Bijective (UnramifiedSource.project G p (punctured p D L F) κ) ∧
    ∀ (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n),
      ord (UnramifiedSource.project G p (punctured p D L F) κ a j) =
        FreeAbelianGroup.toFinsupp (divisor G p c
          (Nonbranch.div (UnramifiedSource.labels G p c h₀) v a)) (image G p (c, j)) := by
  have hv (y) : Nonbranch.IntegralOrder (v y) := by
    apply CompletedOrder.integral (F y) (dy y) d.toRingHom
    rw [Nonbranch.fromDisc, RingHom.comp_assoc, hd, ← IsScalarTower.algebraMap_eq]
  have centre (x : D) (y) : Vanishes (v y) (punctured p D L F (1 ⊗ₜ[A] x) y) ↔ x ∈ y.val := by
    have : y.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
    exact punctured_centre p D L F y _ (CompletedOrder.centre y.val (F y) (dy y)) x
  exact ⟨UnramifiedSource.project_bijective G p c h₀ _ κ v hv centre
    (CompletedOrder.affine_centre c.val dc), UnramifiedSource.project_order_prime G p c h₀ _
    κ v hv centre (CompletedOrder.affine_centre c.val dc)⟩
end

end Liu1912.Fibre.Affine
