module

public import Nonbranch
public import Mathlib.RingTheory.TensorProduct.Pi

/-! The unramified point comparison over L determines all the split coordinates
after base change to any commutative L-algebra, including nonreduced ones. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open Quadratic
open scoped TensorProduct

variable {Y : Type} {F : Y → Type} [∀ y, Field (F y)] [∀ y, Algebra L (F y)]
  {E : Type} [CommRing E] [Algebra L E] {n : ℕ}

/-- Products of extension fields of L are generated additively by their units. -/
theorem difference_units (x : ∀ y, F y) : ∃ a b : (∀ y, F y)ˣ, x = a.val - b.val := by
  classical
  have pick (y : Y) : ∃ u : F y, u ≠ 0 ∧ u - x y ≠ 0 := by
    let c := (algebraMap L (F y)).comp ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C)
    have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
    have : Infinite (F y) := Infinite.of_injective c c.injective
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, x y} : Finset (F y))
    have h : u ≠ 0 ∧ u ≠ x y := by simpa using hu
    exact ⟨u, h.1, sub_ne_zero.mpr h.2⟩
  choose u h h' using pick
  have a : IsUnit u := Pi.isUnit_iff.mpr fun y => isUnit_iff_ne_zero.mpr (h y)
  have b : IsUnit (u - x) := Pi.isUnit_iff.mpr fun y => isUnit_iff_ne_zero.mpr (h' y)
  exact ⟨a.unit, b.unit, (sub_sub_cancel u x).symm⟩

variable (e : E ≃ₐ[L] (∀ y, F y)) (σ : Fin n → E →ₐ[L] L)
  (h : Function.Bijective (fun (a : Eˣ) j =>
    Additive.ofMul (Units.map (σ j).toRingHom.toMonoidHom a)))

include e h in
theorem split_algebra : Function.Bijective (AlgHom.pi σ : E →ₐ[L] (Fin n → L)) := by
  let f : E →ₐ[L] (Fin n → L) := AlgHom.pi σ
  let g := Units.map f.toRingHom.toMonoidHom
  let r : (Fin n → L)ˣ ≃ (Fin n → U) :=
    MulEquiv.piUnits.toEquiv.trans (Equiv.piCongrRight fun _ => Additive.ofMul)
  have hg : Function.Bijective g := (r.bijective.of_comp_iff' g).mp h
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a, b, he⟩ := difference_units (e x)
    let u := Units.mapEquiv e.symm.toMulEquiv
    have hu : x = (u a).val - (u b).val := by
      apply e.injective
      change e x = e (e.symm a.val - e.symm b.val)
      rw [map_sub, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, he]
    rw [hu, map_sub, sub_eq_zero] at hx
    rw [hu, hg.injective (show g (u a) = g (u b) from Units.ext hx), sub_self]
  · intro x
    obtain ⟨a, b, he⟩ := difference_units (F := fun _ : Fin n => L) x
    obtain ⟨u, rfl⟩ := hg.surjective a
    obtain ⟨v, rfl⟩ := hg.surjective b
    exact ⟨u.val - v.val, (map_sub f _ _).trans he.symm⟩

/-- Apply each original projection to the first tensor factor and multiply
its value into the test algebra. -/
def splitProjection (D : Type) [CommRing D] [Algebra L D] (j : Fin n) :
    E ⊗[L] D →ₐ[L] D :=
  (Algebra.TensorProduct.lid L D).toAlgHom.comp
    (Algebra.TensorProduct.map (σ j) (AlgHom.id L D))

theorem splitProjection_tmul {D : Type} [CommRing D] [Algebra L D]
    (x : E) (z : D) (j : Fin n) : splitProjection σ D j (x ⊗ₜ[L] z) = σ j x • z := by
  rw [splitProjection, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_tmul, AlgHom.id_apply]

include e h in
theorem split_points (D : Type) [CommRing D] [Algebra L D] :
    Function.Bijective (fun (a : (E ⊗[L] D)ˣ) (j : Fin n) =>
      Units.map (splitProjection σ D j).toRingHom.toMonoidHom a) := by
  let f := AlgEquiv.ofBijective (AlgHom.pi σ) (split_algebra e σ h)
  let t := ((Algebra.TensorProduct.comm L E D).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := D)) f)).trans
      (Algebra.TensorProduct.piScalarRight L L D (Fin n))
  have ht (x : E ⊗[L] D) (j : Fin n) : splitProjection σ D j x = t x j := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]
    | tmul x z =>
      rw [splitProjection_tmul]
      rfl
  let r : (E ⊗[L] D)ˣ ≃* (Fin n → Dˣ) :=
    (Units.mapEquiv t.toMulEquiv).trans MulEquiv.piUnits
  convert r.bijective using 1
  exact funext fun a => funext fun j => Units.ext (ht a.val j)

end Liu1912.CurveGlobal
