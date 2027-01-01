module

public import CurveCartan

/-! Simple zero of the discriminant on a formal Cartan arc.
The degree of the tame rotation is initially arbitrary. The proof
does not use a reflection on cocharacters, a Jacobian formula or the
stabilizer at a singular Cartan vector. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open Function CurveScheme Quadratic PowerSeries

variable {R : Type} [Fintype R] {G : Type} [Group G] [Finite G] [MulAction G R]
  {l : ℕ} {simple : Fin l → G} (D : Roots R simple)
  {e : ℕ} (he : 0 < e) (r : R → O) (h : ∏ b, r b = X ^ e)
  (hlin : ∀ k, (fun b => coeff k (r b)) ∈ space D.relations)
  (g : G) (hg : g ∈ Subgroup.closure (Set.range simple))
  (hr : ∀ b, r (g • b) = rescale (turn e) (r b))

include he h hlin hg hr in
theorem Roots.reflected_turn :
    1 < e ∧ ∃ a, g = D.s a ∧ coeff 0 (r a) = 0 := by
  obtain ⟨a, k, m, hk, hm, hkm, ha, hk', hlead, ho⟩ :=
    leading_polygon (fun b : R => g • b) he (MulAction.injective g) r h hr
  let u := fun b => coeff 0 (r b)
  let z := fun b => coeff k (r b) / coeff k (r a)
  have hu : u ∈ space D.relations := hlin 0
  have hz : z ∈ space D.relations := by
    have eq : z = (coeff k (r a))⁻¹ • (fun b => coeff k (r b)) := by
      ext b
      simp only [z, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [eq]
    exact Submodule.smul_mem _ _ (hlin k)
  have hz1 : z a = 1 := div_self hk'
  have hop : u (D.s a • a) = 0 := by rw [D.opposite a _ hu, show u a = 0 from ha, neg_zero]
  have hn : z (D.s a • a) = -1 := by rw [D.opposite a _ hz, hz1]
  obtain ⟨hbig, hs, hp⟩ := wall_signs hm (fun b : R => g • b) a (fun b => u b = 0) z
    hlead ho (fun b : R => D.s a • b) (D.simple_wall a) hop hn (D.fixed_im a hz hz1)
  have fix (b : R) : u ((D.s a * g) • b) = u b := by
    rw [mul_smul, D.fixed_base a hu ha]
    change coeff 0 (r (g • b)) = coeff 0 (r b)
    rw [hr, coeff_rescale, pow_zero, one_mul]
  have eq := D.sign_stabilizer (D.s a * g) (Subgroup.mul_mem _ (D.mem a) hg)
    hu hz fix hs (fun b hb hp' => by rw [mul_smul]; exact hp b hb hp')
  refine ⟨hkm ▸ hbig.trans_le (Nat.le_mul_of_pos_left m hk), a, ?_, ha⟩
  exact (inv_eq_of_mul_eq_one_right eq).symm.trans (D.inv a)

include he h hlin hg hr in
theorem Roots.simple_zero (period : ∀ m : ℕ, g ^ m = 1 → e ∣ m) :
    e = 2 ∧ ∃ a, g = D.s a ∧ coeff 0 (r a) = 0 := by
  obtain ⟨hbig, a, hg', ha⟩ := D.reflected_turn he r h hlin g hg hr
  have le := Nat.le_of_dvd (show 0 < 2 by decide) (period 2 (by rw [hg', sq, D.involution]))
  exact ⟨by omega, a, hg', ha⟩

end Liu1912.Cartan
