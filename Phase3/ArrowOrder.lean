module

public import ArrowInduced

/-! Detect the neutral subgroup on the actual image using
all geometric characters. In particular every regular unit maps
into it, before comparing with either divisor model. -/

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
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) {D : Type} [Field D] [Algebra F D]
  [Algebra F L] (v : H →ₐ[F] L) [Algebra D L] [IsScalarTower F D L]
  (σ : Fin n → D ⊗[F] E →ₐ[D] L)
  (hs : ∀ j a b, σ j (a ⊗ₜ[F] b) = algebraMap D L a * v (u j b))
  {Ω : Type} [Field Ω] [Algebra D Ω] [Algebra L Ω] [IsScalarTower D L Ω]
  (B : ValuationSubring Ω) (hB : Dominates B)

include hs hμ hB in
theorem neutral_iff (q : S →ₐ[F] D) :
    image μ C q ∈ C.neutral D B ↔
      ∀ x : M, (∑ j, f j x * ord (factor W σ q j)) = 0 := by
  let _ := Algebra.compHom Ω (algebraMap F L)
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F D Ω := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply F L Ω, IsScalarTower.algebraMap_apply F D L,
      ← IsScalarTower.algebraMap_apply D L Ω]
  rw [C.neutral_generic]
  let s := specialize ((IsScalarTower.toAlgHom F L Ω).comp v) e
  have hx (x : M) :
      B.valuation (C.geometricPoint D (image μ C q) (power s x (.single 1 1))) = 1 ↔
        (∑ j, f j x * ord (factor W σ q j)) = 0 := by
    rw [power_generator]
    unfold s
    rw [geometric_read]
    change B.valuation (algebraMap L Ω (extendToL (q.comp μ) (specialize v e (mon M x)))) = 1 ↔ _
    rw [local_read W e u f μ hμ v σ hs, zero_order B hB (Units.ne_zero _)]
    change ord (∑ j, f j x • factor W σ q j) = 0 ↔ _
    simp only [map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id]
  constructor
  · exact fun h x => (hx x).mp (h (power s x))
  · intro h χ
    obtain ⟨x, rfl⟩ := (power_bijective s).2 χ
    exact (hx x).mpr (h x)

variable {X Y : Scheme.{0}} {Γ : Type} [Group Γ] [Finite Γ] {ρ : Γ →* Aut Y}
  {g : Y ⟶ X} [IsAffineHom g] {hg : ∀ γ, (ρ γ).asIso.hom ≫ g = g}
  [MulAction Γ (Fin n)] {y : Y} {dc : completedAt y ≃+* O}

include hμ hB in
theorem regular_units (P : CurveQuotient.Presentation ρ g hg (Fin n) y dc D (D ⊗[F] E))
    (read : ∀ j a z, P.σ j (a ⊗ₜ[F] z) = algebraMap D L a * v (u j z)) :
    UnitsIntoNeutral W μ C B P.e := by
  intro q a ha
  have h (j) : ord (factor W P.σ q j) = 0 := by
    change (P.σ j (weilUnit W q).val).order = 0
    rw [← P.localRead_apply, ← ha, P.localRead_regular]
    exact order_coe_of_unit ((a.isUnit.map (CurveQuotient.read ρ g hg y j)).map dc)
  rw [neutral_iff W e u f μ hμ C v P.σ read B hB]
  intro x
  simp only [h, mul_zero, Finset.sum_const_zero]

end Liu1912.Arrow
