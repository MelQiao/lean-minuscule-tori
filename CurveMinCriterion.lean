module

public import CurveMinCover

/-! A central direction cannot be ignored in the definition of Xmin.
For a finite base, finiteness of Xmin is equivalent to the root-system
condition. This uses no classification or integrality assumptions. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Function Submodule Set

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

theorem central_infinite (y : N) (hn : y ≠ 0) (hy : ∀ a, P.root' a y = 0) :
    Infinite (Xmin P) := by
  let f : ℕ → Xmin P := fun n => ⟨(↑(n + 1) : ℂ) • y, by
    refine ⟨smul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hn, ?_⟩
    intro a
    simp [map_smul, hy]⟩
  apply Infinite.of_injective f
  intro n m h
  have e : (↑(n + 1) : ℂ) = ↑(m + 1) :=
    smul_left_injective ℂ hn (congrArg Subtype.val h)
  exact Nat.succ.inj (by exact_mod_cast e)

theorem root_span [Finite (Xmin P)] : span ℂ (range P.root) = ⊤ := by
  by_contra h
  obtain ⟨f, hf, hk⟩ := (span ℂ (range P.root)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  obtain ⟨y, hy⟩ := P.flip.toPerfPair.surjective f
  have hn : y ≠ 0 := by
    intro hz
    exact hf (hy.symm.trans (by rw [hz, map_zero]))
  refine (central_infinite (P := P) y hn ?_).not_finite inferInstance
  intro a
  change P.flip.toPerfPair y (P.root a) = _
  rw [hy]
  exact hk (subset_span (mem_range_self _))

variable (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)

include B ι in
theorem system_of_span (h : span ℂ (range P.root) = ⊤) : P.IsRootSystem := by
  let _ := Fintype.ofEquiv (Fin r) ι
  let b : Module.Basis B.support ℂ M := Module.Basis.mk B.linearIndepOn_root (by
    change ⊤ ≤ span ℂ (range (P.root ∘ ((↑) : B.support → R)))
    rw [Set.range_comp, Subtype.range_coe, B.span_root_support]
    exact h.ge)
  have : FiniteDimensional ℂ M := FiniteDimensional.of_finite_basis b (Set.toFinite _)
  have : FiniteDimensional ℂ N := FiniteDimensional.of_injective _ P.flip.toPerfPair.injective
  have dim : Fintype.card B.support = Module.finrank ℂ N := by
    rw [← Module.finrank_eq_card_basis b, P.flip.toPerfPair.finrank_eq, Subspace.dual_finrank_eq]
  refine ⟨h, ?_⟩
  have hc : LinearIndependent ℂ (P.coroot ∘ ((↑) : B.support → R)) :=
    B.linearIndepOn_coroot
  have e := hc.span_eq_top_of_card_eq_finrank' dim
  rw [Set.range_comp, Subtype.range_coe, B.span_coroot_support] at e
  exact e

include B ι in
theorem finite_iff : Finite (Xmin P) ↔ P.IsRootSystem := by
  constructor
  · intro h
    exact system_of_span B ι root_span
  · intro h
    exact finite B ι

variable [Fintype R] [P.IsCrystallographic] [P.IsReduced]
    {n : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}

theorem labels_iff (c : Numbered B ι T) (h : T.Checked) :
    Nonempty (Fin n ≃ Xmin P) ↔ P.IsRootSystem := by
  constructor
  · rintro ⟨e⟩
    exact (finite_iff B ι).mp (Finite.of_equiv _ e)
  · intro hs
    exact ⟨labels c h⟩

end Liu1912.Cartan.Based.Xmin
