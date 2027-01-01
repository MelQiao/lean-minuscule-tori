module

public import CurveSource

/-! Liu v3, Proposition 19.13, Step 2, p. 384. A parameter on one completed
disc and the constant one on the others give a point on the punctured fibre.
The values of its coordinates are the actual formal pullbacks. -/

@[expose] public section
noncomputable section
namespace Liu1912
open Curve Quadratic TensorProduct
open scoped Pointwise

namespace Curve
open Fibre.Affine

variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D] {p : Ideal A}

/-- A parameter at a specified point, with value exactly one on every other disc. -/
structure TestFunction (y : p.primesOver D) (a : ∀ z : p.primesOver D, discAt z) : Prop where
  parameter : Irreducible (a y)
  elsewhere : ∀ z, z ≠ y → a z = 1

theorem extend_parameter (y : p.primesOver D) (t : discAt y) (ht : Irreducible t) :
    ∃ a : ∀ z : p.primesOver D, discAt z, TestFunction y a ∧ a y = t := by
  classical
  let a := Function.update (fun z : p.primesOver D => (1 : discAt z)) y t
  have he : a y = t := Function.update_self _ _ _
  exact ⟨a, ⟨he.symm ▸ ht, fun _ h => Function.update_of_ne h _ _⟩, he⟩

variable [Algebra ℂ D] {F : Type} [Field F] [Algebra A F] (M : Model p F D)

include M in
theorem Model.exists_test (y : p.primesOver D) :
    ∃ a : ∀ z : p.primesOver D, discAt z, TestFunction y a := by
  obtain ⟨a, ha, _⟩ := extend_parameter y ((M.dy y).symm PowerSeries.X)
    (PowerSeries.irreducible_X.map (M.dy y).symm)
  exact ⟨a, ha⟩

include M in
theorem Model.test_nonzero {y : p.primesOver D} {a : ∀ z : p.primesOver D, discAt z}
    (ha : TestFunction y a) (z : p.primesOver D) : a z ≠ 0 := by
  apply (map_ne_zero_iff _ (M.dy z).injective).mp
  by_cases hz : z = y
  · subst z
    exact (ha.parameter.map (M.dy y)).ne_zero
  · rw [ha.elsewhere z hz, map_one]
    exact one_ne_zero

/-- A regular tuple represents a unit after puncturing exactly when none of
its components is the zero series. A parameter need not be a unit on the disc. -/
theorem Model.realize_iff (a : ∀ z : p.primesOver D, discAt z) :
    (∀ z, a z ≠ 0) ↔ ∃ x : (F ⊗[A] D)ˣ, (M.units x).val = M.regular a := by
  refine ⟨M.realize a, ?_⟩
  rintro ⟨x, hx⟩ z hz
  have h := (LocalFactors.component (M.units x) z).toMul.ne_zero
  change (M.units x).val z ≠ 0 at h
  rw [hx, Model.regular, hz, map_zero] at h
  exact h rfl

theorem Model.parameter_order {y : p.primesOver D} {a : ∀ z : p.primesOver D, discAt z}
    (ht : Irreducible (a y)) {x : (F ⊗[A] D)ˣ} (hx : (M.units x).val = M.regular a) :
    (M.v y).val (LocalFactors.component (M.units x) y) = 1 := by
  change (CompletedOrder.fieldMap (M.F y) (M.dy y) ((M.units x).val y)).order = 1
  rw [hx, Model.regular, CompletedOrder.fieldMap_apply]
  exact order_coe_parameter (ht.map (M.dy y))

end Curve

namespace Fibre.Affine

variable {G : Type} [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] {n : ℕ} [MulAction G (Fin n)]
  {p : Ideal A} {c : p.primesOver B} {dc : discAt c ≃+* O}

local notation "D" => (invariant G A B (Fin n))
local notation "Y" => p.primesOver D

theorem onFormalFibre_one (i : Fin n) {a : ∀ y : Y, discAt y}
    (ha : a (image G p (c, i)) = 1) : onFormalFibre G p c dc i a = 1 := by
  rw [onFormalFibre, ha, map_one, map_one, map_one]

variable [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]

section
variable {r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [Finite G] [IsGaloisGroup G A B]
  {b : Branch T} {s : G} {h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s}
  {hs : ∀ i, s • i = b.s i} [Algebra A K]

/-- One choice of charts works simultaneously for all formal functions and
all labels. A moved pair has two conjugate values above a single parameter. -/
theorem RamifiedAt.test_functions (H : RamifiedAt G p c b s h hs dc)
    {R : Type} [CommRing R] [Algebra K R] (W : Weil R (K ⊗[A] D)) :
    ∃ (M : Model p K D) (π : Fin n → (∀ y, M.F y) →ₐ[K] L) (S : Source b R),
      (∀ i f, π i (M.e (1 ⊗ₜ[A] f)) = CompletedOrder.affine c.val dc (projection G i f)) ∧
      (∀ i a, π i (M.regular a) = onFormalFibre G p c dc i a) ∧
      (∀ i, S.split (mon _ (FreeAbelianGroup.of i)) =
        (W.coordinate ((π i).comp M.e.toAlgHom)).val) ∧
      let represents := fun (a : ∀ y : Y, discAt y) (q : R →ₐ[K] K) =>
        (M.units (W.points q)).val = M.regular a ∧
        ∀ i, (S.tuple q i).toMul.val = onFormalFibre G p c dc i a
      (∀ a, (∀ y, a y ≠ 0) ↔ ∃ q, represents a q) ∧
      ∀ j a, TestFunction (image G p (c, j)) a → ∃ q, represents a q ∧
        (b.s j = j → ord (S.tuple q j) = 2) ∧
        (b.s j ≠ j → ord (S.tuple q j) = 1 ∧ ord (S.tuple q (b.s j)) = 1) ∧
        (S.tuple q (b.s j)).toMul.val = twist (S.tuple q j).toMul.val ∧
        ∀ i, i ≠ j → i ≠ b.s j → (S.tuple q i).toMul.val = 1 := by
  obtain ⟨_, M, π, hf, hp, hw⟩ := H
  obtain ⟨S, hS, ho, _⟩ := hw R W
  have rep (a : ∀ y : Y, discAt y) : (∀ y, a y ≠ 0) ↔
      ∃ q : R →ₐ[K] K, (M.units (W.points q)).val = M.regular a ∧
        ∀ i, (S.tuple q i).toMul.val = onFormalFibre G p c dc i a := by
    rw [M.realize_iff]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨q, rfl⟩ := W.points.surjective x
      refine ⟨q, hx, ?_⟩
      intro i
      change Quadratic.extend q (S.split (mon _ (FreeAbelianGroup.of i))) = _
      rw [hS, Weil.evaluation]
      change π i (M.units (W.points q)).val = _
      rw [hx, hp]
    · rintro ⟨q, hx, _⟩
      exact ⟨W.points q, hx⟩
  refine ⟨M, π, S, hf, hp, hS, rep, ?_⟩
  intro j a ha
  obtain ⟨q, hx, hv⟩ := (rep a).mp (M.test_nonzero ha)
  have hj := ho q j
  rw [M.parameter_order ha.parameter hx, mul_one] at hj
  refine ⟨q, ⟨hx, hv⟩, fun e => hj.trans (ite_eq_left e), ?_, ?_, ?_⟩
  · intro e
    have h1 := hj.trans (ite_eq_right e)
    rw [S.equivariant]
    exact ⟨h1, (disc.invariant _).trans h1⟩
  · exact congrArg (fun z : U => z.toMul.val) (S.equivariant q j)
  · intro i hi hi'
    rw [hv]
    apply onFormalFibre_one
    apply ha.elsewhere
    intro e
    rw [← labels_proj G p c b s h hs, ← labels_proj G p c b s h hs,
      Equiv.apply_eq_iff_eq, b.proj_eq] at e
    exact e.elim hi hi'
end

/-- At an unramified point the projected unit has one parameter and all
other coordinates equal to one. Distinct labels are detected by the orders
of units, using the bijection in the comparison itself. -/
theorem UnramifiedAt.test_functions [Algebra A L] (H : UnramifiedAt (n := n) G p c dc) :
    ∃ (M : Model p L D) (π : Fin n → (∀ y, M.F y) →ₐ[L] L),
      (∀ i f, π i (M.e (1 ⊗ₜ[A] f)) = CompletedOrder.affine c.val dc (projection G i f)) ∧
      (∀ i a, π i (M.regular a) = onFormalFibre G p c dc i a) ∧
      let P := fun (x : (L ⊗[A] D)ˣ) (i : Fin n) =>
        Additive.ofMul (Units.map (π i).toRingHom.toMonoidHom (M.units x))
      let represents := fun (a : ∀ y : Y, discAt y) (x : (L ⊗[A] D)ˣ) =>
        (M.units x).val = M.regular a ∧
        ∀ i, (P x i).toMul.val = onFormalFibre G p c dc i a
      (∀ a, (∀ y, a y ≠ 0) ↔ ∃ x, represents a x) ∧
      ∀ j a, TestFunction (image G p (c, j)) a → ∃ x, represents a x ∧
        ord (P x j) = 1 ∧ ∀ i, i ≠ j → (P x i).toMul.val = 1 := by
  obtain ⟨M, π, hf, hp, bij, ho⟩ := H
  let P := fun (x : (L ⊗[A] D)ˣ) (i : Fin n) =>
    Additive.ofMul (Units.map (π i).toRingHom.toMonoidHom (M.units x))
  have rep (a : ∀ y : Y, discAt y) : (∀ y, a y ≠ 0) ↔
      ∃ x : (L ⊗[A] D)ˣ, (M.units x).val = M.regular a ∧
        ∀ i, (P x i).toMul.val = onFormalFibre G p c dc i a := by
    rw [M.realize_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, hx, ?_⟩
      intro i
      change π i (M.units x).val = _
      rw [hx, hp]
    · rintro ⟨x, hx, _⟩
      exact ⟨x, hx⟩
  refine ⟨M, π, hf, hp, rep, ?_⟩
  intro j a ha
  obtain ⟨x, hx, hv⟩ := (rep a).mp (M.test_nonzero ha)
  refine ⟨x, ⟨hx, hv⟩, (ho x j).trans (M.parameter_order ha.parameter hx), ?_⟩
  intro i hi
  rw [hv]
  apply onFormalFibre_one
  apply ha.elsewhere
  intro he
  obtain ⟨v, hv⟩ := bij.surjective (fun l => if l = j then u else 0)
  let order (y : Y) := (M.v y).val (LocalFactors.component (M.units v) y)
  have eq : ord (P v i) = ord (P v j) :=
    (ho v i).trans ((congrArg order he).trans (ho v j).symm)
  change P v = _ at hv
  simp only [hv, ite_eq_right hi, ite_true, map_zero, show ord u = 1 from disc.uniformizer] at eq
  exact zero_ne_one eq

end Fibre.Affine
end Liu1912
