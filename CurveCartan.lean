module

public import CurveRootAverage
public import CurveRootWall

/-! Linear input for the Cartan argument in Liu v3, pp. 369–372.
The equations are integral relations among roots. For a basis of simple
roots one can take the expansions of every root in that basis. No condition
here concerns the stabilizer of a singular Cartan element or of a curve point. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open Function CurveScheme

variable {R : Type} [Fintype R]

def equations (E : Set (R → ℤ)) {B : Type} [CommRing B] (v : R → B) : Prop :=
  ∀ c ∈ E, ∑ b, (c b : B) * v b = 0

def space (E : Set (R → ℤ)) : Submodule ℂ (R → ℂ) where
  carrier := {v | equations E v}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro v w hv hw c hc
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv c hc, hw c hc, zero_add]
  smul_mem' := by
    intro a v hv c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hv c hc, mul_zero]

variable {G : Type} [Group G] [MulAction G R] {l : ℕ} {simple : Fin l → G}

/-- Root data and the regular freeness on the Cartan stated on p. 372.
Only the Weyl subgroup acts freely on regular vectors with the auxiliary
point held fixed. Diagram automorphisms must not be included in this hypothesis. -/
structure Roots (R : Type) [Fintype R] [MulAction G R] (simple : Fin l → G) where
  relations : Set (R → ℤ)
  s : R → G
  reflection : ∀ a, Table.IsReflection simple (s a)
  involution : ∀ a, s a * s a = 1
  opposite : ∀ a, ∀ x ∈ space relations, x (s a • a) = -x a
  formula : ∀ a b, ∃ c : ℤ, ∀ x ∈ space relations, x (s a • b) = x b - c * x a
  stable : ∀ g ∈ Subgroup.closure (Set.range simple), ∀ x ∈ space relations,
    (fun b => x (g • b)) ∈ space relations
  free : ∀ g ∈ Subgroup.closure (Set.range simple), ∀ x ∈ space relations,
    (∀ b, x b ≠ 0) → (∀ b, x (g • b) = x b) → g = 1

variable (D : Roots R simple)

theorem Roots.mem (a : R) : D.s a ∈ Subgroup.closure (Set.range simple) := by
  obtain ⟨i, g, hg, h⟩ := D.reflection a
  rw [h]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (Subgroup.subset_closure ⟨i, rfl⟩))
    (Subgroup.inv_mem _ hg)

theorem Roots.inv (a : R) : (D.s a)⁻¹ = D.s a :=
  inv_eq_of_mul_eq_one_right (D.involution a)

theorem Roots.simple_wall (a : R) : Involutive (fun b : R => D.s a • b) := by
  intro b
  exact (mul_smul (D.s a) (D.s a) b).symm.trans (by rw [D.involution, one_smul])

theorem Roots.fixed_base (a : R) {v : R → ℂ} (h : v ∈ space D.relations)
    (ha : v a = 0) (b : R) : v (D.s a • b) = v b := by
  obtain ⟨c, e⟩ := D.formula a b
  rw [e v h, ha, mul_zero, sub_zero]

theorem Roots.fixed_im (a : R) {v : R → ℂ} (h : v ∈ space D.relations)
    (ha : v a = 1) (b : R) : (v (D.s a • b)).im = (v b).im := by
  obtain ⟨c, e⟩ := D.formula a b
  rw [e v h, ha, mul_one, Complex.sub_im, Complex.intCast_im, sub_zero]

variable [Finite G]

theorem Roots.sign_stabilizer (g : G) (hg : g ∈ Subgroup.closure (Set.range simple))
    {u v : R → ℂ} (hu : u ∈ space D.relations) (hv : v ∈ space D.relations)
    (h : ∀ b, u (g • b) = u b)
    (hs : ∀ b, u b = 0 → Positive (v b) ∨ Positive (-(v b)))
    (hp : ∀ b, u b = 0 → Positive (v b) → Positive (v (g • b))) : g = 1 := by
  obtain ⟨x, hx, hreg, hfix⟩ := fixed_regular (fun b : R => g • b) (orderOf g)
    (orderOf_pos g) (fun b => by rw [smul_iterate_apply, pow_orderOf_eq_one, one_smul])
    u v h hs hp _ hu hv (D.stable g hg)
  exact D.free g hg x hx hreg hfix

end Liu1912.Cartan
