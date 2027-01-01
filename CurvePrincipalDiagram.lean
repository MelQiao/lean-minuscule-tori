module

public import CurvePrincipalAction

/-! Pinned diagram automorphisms fix the principal elements.
The action on the actual Cartan is dual to the inverse action
on weights. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} (pin : Xmin.Pinned η B)
    (a : Δ) (g : L ≃ₗ[ℂ] L) (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆)
    (he : ∀ i, g (b.e i) = b.e (pin.nodes ι a i))
    (hf : ∀ i, g (b.f i) = b.f (pin.nodes ι a i))

include pin ι in
theorem grade_fixed : (η a⁻¹).coweightEquiv (grading B) = grading B := by
  apply Xmin.simple_ext B ι
  intro i
  obtain ⟨j, rfl⟩ := (Finite.surjective_of_injective (pin.injective ι a)) i
  rw [simple_grade, map_inv, RootPairing.Equiv.coweightEquiv_inv, pin.index]
  exact ((η a).root'_coweightEquiv _ _).trans (simple_grade B _)

omit [P.IsRootSystem] in
include hf in
theorem lower_fixed : g (lowering b) = lowering b := by
  unfold lowering
  rw [map_sum]
  simp only [hf]
  exact Equiv.sum_comp (Equiv.ofBijective _ ⟨pin.injective ι a, Finite.surjective_of_injective
    (pin.injective ι a)⟩) b.f

include he hf hg in
theorem cartan_move (v : N) : g (cartan B ι b v) = cartan B ι b ((η a⁻¹).coweightEquiv v) := by
  have h : g.toLinearMap.comp (cartan B ι b) =
      (cartan B ι b).comp (η a⁻¹).coweightEquiv.toLinearMap := by
    apply (simpleCoroots B ι).ext
    intro i
    change g (cartan B ι b (simpleCoroots B ι i)) =
      cartan B ι b ((η a⁻¹).coweightEquiv (simpleCoroots B ι i))
    have e : (η a⁻¹).coweightEquiv (P.coroot (ι i).val) =
        P.coroot (ι (pin.nodes ι a i)).val := by
      rw [map_inv, RootPairing.Equiv.coweightEquiv_inv, pin.index]
      apply (η a).coweightEquiv.symm_apply_eq.mpr
      symm
      have hc := (η a).toHom.coroot_coweightMap
      simpa using congr($hc ((η a).indexEquiv (ι i).val))
    rw [simpleCoroots_apply, e, cartan_simple, cartan_simple, ← (b.sl2 i).lie_e_f, hg, he, hf,
      (b.sl2 _).lie_e_f]
  exact DFunLike.congr_fun h v

include he hf hg in
theorem raising_fixed : g (raising B ι b) = raising B ι b := by
  have eq : ∀ v, g (raiseMap B ι b v) = raiseMap B ι b ((η a⁻¹).coweightEquiv v) := by
    intro v
    have hj : g (raiseMap B ι b v) ∈ Submodule.span ℂ (Set.range b.e) := by
      rw [raiseMap, Module.Basis.constr_apply_fintype, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul, he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    rw [← raise_range B ι] at hj
    obtain ⟨w, hw⟩ := hj
    rw [← hw]
    apply congrArg (raiseMap B ι b)
    apply cartan_injective B ι b
    rw [← lower_map, hw, ← cartan_move B ι b pin a g hg he hf, ← lower_map,
      hg, lower_fixed B ι b pin a g hf]
  rw [raising, eq, map_smul, grade_fixed B ι pin a]

end Liu1912.Cartan.Based.Principal
