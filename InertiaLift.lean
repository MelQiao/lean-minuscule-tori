module

public import GenericSheets
public import ProductPlace

/-! Recover a lift of the quadratic involution by independence of characters.
The centre of the affine embedding forces this lift to stabilize c. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open scoped Pointwise
open LocalFactors Quadratic

variable (G : Type) [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [Finite G] [IsGaloisGroup G A B]
  [Algebra A K] [Algebra A L] [IsScalarTower A K L]
  (κ : B →ₐ[A] L) (inj : Function.Injective κ)

include inj in
theorem conjugate_embedding : ∃ g : G, ∀ x, κ (g • x) = twist (κ x) := by
  classical
  let _ := Fintype.ofFinite G
  let ρ (g : G) := κ.toRingHom.comp (MulSemiringAction.toRingHom G B g)
  let τ (g : G) := involution.toRingHom.comp (ρ g)
  have ri : Function.Injective ρ := by
    let _ : FaithfulSMul G B := IsGaloisGroup.faithful A
    exact fun i j e => FaithfulSMul.eq_of_smul_eq_smul (α := B)
      (fun x => inj (DFunLike.congr_fun e x))
  have ti : Function.Injective τ := by
    exact fun i j e => ri (RingHom.ext (fun x => involution.injective (DFunLike.congr_fun e x)))
  by_contra! h
  have disjoint (i j : G) : ρ i ≠ τ j := by
    intro e
    obtain ⟨x, hx⟩ := h (i * j⁻¹)
    apply hx
    rw [mul_smul]
    have eq : κ (i • j⁻¹ • x) = twist (κ (j • j⁻¹ • x)) := DFunLike.congr_fun e (j⁻¹ • x)
    rwa [smul_inv_smul] at eq
  let f : G ⊕ G → B →+* L := Sum.elim ρ τ
  have fi : Function.Injective f := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (ri e)
    · exact (disjoint i j e).elim
    · exact (disjoint j i e.symm).elim
    · exact congrArg Sum.inr (ti e)
  have independent : LinearIndependent L (fun (k : G ⊕ G) (x : B) => f k x) :=
    (linearIndependent_monoidHom B L).comp (fun k => (f k).toMonoidHom)
      (fun _ _ e => fi (RingHom.ext fun x => DFunLike.congr_fun e x))
  let a : G ⊕ G → L := Sum.elim (fun _ => 1) (fun _ => 0)
  let b : G ⊕ G → L := Sum.elim (fun _ => 0) (fun _ => 1)
  have eq : a (.inl 1) = b (.inl 1) := by
    refine (Fintype.linearIndependent_iffₛ.mp independent) a b ?_ (.inl 1)
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type, a, b, Sum.elim_inl,
      Sum.elim_inr, smul_eq_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    change (∑ g : G, κ (g • x)) = ∑ g : G, involution (κ (g • x))
    have fixed (i : G) : i • (∑ g : G, g • x) = ∑ g : G, g • x := by
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft i) _ _ (fun g => (mul_smul i g x).symm)
    obtain ⟨z, hz⟩ := (IsGaloisGroup.isInvariant (G := G) (A := A)).isInvariant _ fixed
    rw [← map_sum, ← map_sum, ← map_sum, ← hz, κ.commutes, IsScalarTower.algebraMap_apply A K L]
    exact (involution.commutes _).symm
  exact one_ne_zero eq

theorem twist_vanishes (a : L) : Vanishes upstairs (twist a) ↔ Vanishes upstairs a := by
  have f (x : L) : Vanishes upstairs x → Vanishes upstairs (twist x) := by
    rintro (rfl | ⟨w, rfl, hw⟩)
    · exact Or.inl (map_zero involution)
    · exact Or.inr ⟨sigma w, rfl, (disc.invariant w).symm ▸ hw⟩
  exact ⟨fun h => twist_twice a ▸ f (twist a) h, f a⟩

include inj in
theorem inertia_lift (p : Ideal A) (c : p.primesOver B)
    (above : ∀ a, Vanishes upstairs (κ a) ↔ a ∈ c.val) :
    ∃ g : G, g • c = c ∧ ∀ a, κ (g • a) = twist (κ a) := by
  obtain ⟨g, hg⟩ := conjugate_embedding G κ inj
  refine ⟨g, ?_, hg⟩
  apply Subtype.ext
  ext a
  change a ∈ g • c.val ↔ a ∈ c.val
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← above, ← above a]
  have eq := hg (g⁻¹ • a)
  rw [smul_inv_smul] at eq
  rw [eq, twist_vanishes]

end Liu1912.Fibre.Affine
