module

public import CurveWeilChange
public import CurveIntegralOrders

/-! Failure without the generic-point condition. A transposition of
projections can be hidden from the local readings by changing the
presentation. A fixed unit of the original tensor product detects it. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre Quadratic Curve
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {f : Y ⟶ X} [AlgebraicGeometry.IsFinite f]
  {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {n : ℕ} [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
  {y : Y} {v : completedAt y ≃+* O}
  [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n))]
  [Algebra X.functionField L]
local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))
local notation "F₀" => (Scheme.functionField X)
local notation "E₀" => (Scheme.functionField Z)
local notation "B" => (L ⊗[F₀] E₀)

theorem swap_without_generic (i j : Fin n) (hij : i ≠ j) :
    letI := (genericPull l).toAlgebra
    ∀ P : Presentation ρ f hf (Fin n) y v L B,
      Generic f ρ hf y L v P →
      Function.Bijective (AlgHom.pi P.σ : B →ₐ[L] (Fin n → L)) →
      ∃ Q : Presentation ρ f hf (Fin n) y v L B,
        (∀ k, Q.σ k = P.σ (Equiv.swap i j k)) ∧
        (∀ k, Q.localRead k = P.localRead k) ∧
        (∃ u : Bˣ, Q.σ i u.val ≠ P.σ i u.val) ∧
        ¬ Generic f ρ hf y L v Q := by
  let _ := (genericPull l).toAlgebra
  intro P hP bij
  let a : B ≃+* (Fin n → L) := (AlgEquiv.ofBijective (AlgHom.pi P.σ) bij).toRingEquiv
  let sw := Equiv.swap i j
  let swr : (Fin n → L) ≃+* (Fin n → L) := {
    toFun := fun x k => x (sw k)
    invFun := fun x k => x (sw k)
    left_inv := by intro x; funext k; change x (sw (sw k)) = x k; simp [sw]
    right_inv := by intro x; funext k; change x (sw (sw k)) = x k; simp [sw]
    map_add' := by intros; rfl
    map_mul' := by intros; rfl }
  let qe := (a.trans (swr.trans a.symm)).trans P.e
  have hσ (k : Fin n) (x : Meromorphic l (f y)) : P.σ (sw k) (qe.symm x) = P.σ k (P.e.symm x) := by
    change (a (a.symm (swr.symm (a (P.e.symm x))))) (sw k) = _
    rw [RingEquiv.apply_symm_apply]
    change a (P.e.symm x) (sw (sw k)) = _
    rw [show sw (sw k) = k by simp [sw]]
    rfl
  let Q : Presentation ρ f hf (Fin n) y v L B :=
    ⟨qe, fun k => P.σ (sw k), fun k t => (hσ k _).trans (P.pull k t)⟩
  let t : L := HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X
  have ht : t ≠ 0 := by
    intro h
    have he : (PowerSeries.X : O) = 0 := HahnSeries.ofPowerSeries_injective
      (h.trans (map_zero (HahnSeries.ofPowerSeries ℤ ℂ)).symm)
    exact PowerSeries.X_ne_zero he
  have ht' : t ≠ 1 := by
    intro h
    have he : (PowerSeries.X : O) = 1 := HahnSeries.ofPowerSeries_injective
      (h.trans (map_one (HahnSeries.ofPowerSeries ℤ ℂ)).symm)
    have hh := congrArg PowerSeries.constantCoeff he
    rw [PowerSeries.constantCoeff_X, map_one] at hh
    exact zero_ne_one hh
  let x : Fin n → L := fun k => if k = i then t else 1
  let y' : Fin n → L := fun k => if k = i then t⁻¹ else 1
  have xx : x * y' = 1 := by
    funext k
    change x k * y' k = 1
    by_cases h : k = i
    · rw [show x k = t by simp [x,h], show y' k = t⁻¹ by simp [y',h]]
      exact mul_inv_cancel₀ ht
    · simp [x,y',h]
  have hx : a.symm x * a.symm y' = 1 := by rw [← map_mul, xx, map_one]
  have yy : y' * x = 1 := by
    funext k
    change y' k * x k = 1
    by_cases h : k = i
    · rw [show x k = t by simp [x,h], show y' k = t⁻¹ by simp [y',h]]
      exact inv_mul_cancel₀ ht
    · simp [x,y',h]
  have hy : a.symm y' * a.symm x = 1 := by rw [← map_mul, yy, map_one]
  let u : Bˣ := ⟨a.symm x, a.symm y', hx, hy⟩
  have hu : Q.σ i u.val ≠ P.σ i u.val := by
    change a (a.symm x) (sw i) ≠ a (a.symm x) i
    rw [RingEquiv.apply_symm_apply]
    rw [show x (sw i) = 1 by simp [x, sw, hij.symm], show x i = t by simp [x]]
    exact Ne.symm ht'
  refine ⟨Q, fun _ => rfl, Q.localRead_unique P, ⟨u, hu⟩, ?_⟩
  intro hQ
  have eq := generic_unique f ρ hf y P Q hP hQ (fun _ _ h => bij.1 (funext h))
  exact hu (congrArg (fun R => R.σ i u.val) eq.symm)

end Liu1912.CurveGlobal

