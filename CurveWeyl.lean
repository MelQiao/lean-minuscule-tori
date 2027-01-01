module

public import CurveGenerators

/-! All root reflections occur over the same branch value. A short path
of braid relations gives an explicit Weyl conjugator on weight labels.
No enumeration of the exceptional groups is needed. -/

@[expose] public section
namespace Liu1912.Table

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}

/-- Each simple reflection other than the chosen one can be moved closer
to it by an edge with braid length three. -/
def Paths (T : Table n r k) (c : Fin r) (height : Fin r → ℕ) : Prop :=
  ∀ i, i ≠ c → ∃ j, height j < height i ∧
    ∀ x, T.s j (T.s i (T.s j x)) = T.s i (T.s j (T.s i x))

theorem paths_D4 : D4.table.Paths 1 (#v[1, 0, 1, 1].get) := by
  unfold Paths
  decide +kernel

theorem paths_E6 : E6.table.Paths 3 (#v[2, 1, 1, 0, 1, 2].get) := by
  unfold Paths
  decide +kernel

variable {G : Type} [Group G] [MulAction G (Fin n)]
    (a : Fin r → G) (ha : ∀ i j, a i • j = T.s i j)
    {c : Fin r} {height : Fin r → ℕ} (path : T.Paths c height)

include ha path in
theorem simple_path (i : Fin r) :
    ∃ g ∈ Subgroup.closure (Set.range a), ∀ x, g • T.s c x = T.s i (g • x) := by
  induction i using WellFounded.induction (measure height).wf with
  | h i ih =>
    by_cases e : i = c
    · exact ⟨1, Subgroup.one_mem _, by simp [e]⟩
    obtain ⟨j, hj, braid⟩ := path i e
    obtain ⟨g, hg, h⟩ := ih j hj
    have mem (u) : a u ∈ Subgroup.closure (Set.range a) := Subgroup.subset_closure ⟨u, rfl⟩
    refine ⟨a j * a i * g, Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem j) (mem i)) hg, ?_⟩
    intro x
    simp only [mul_smul, h, ha, braid]

include ha path in
theorem reflection_path (hl : T.LocalData) {w} (hw : T.Reflection w) :
    ∃ g ∈ Subgroup.closure (Set.range a), ∀ x, g • T.s c x = w (g • x) := by
  induction hw with
  | simple i => exact simple_path a ha path i
  | @conj i w _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    refine ⟨a i * g, Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) hg, ?_⟩
    intro x
    simp only [Function.comp_apply, mul_smul, ha, h, hl.invol]

include ha path in
theorem conjugate_to_label (hl : T.LocalData) (s : G) (hs : T.Reflection (fun j => s • j))
    {w} (hw : T.Reflection w) :
    ∃ g ∈ Subgroup.closure (Set.range a), ∀ x, (g * s * g⁻¹) • x = w x := by
  obtain ⟨u, hu, eu⟩ := reflection_path a ha path hl hs
  obtain ⟨v, hv, ev⟩ := reflection_path a ha path hl hw
  refine ⟨v * u⁻¹, Subgroup.mul_mem _ hv (Subgroup.inv_mem _ hu), ?_⟩
  intro x
  rw [mul_smul, mul_inv_rev, inv_inv, mul_smul, mul_smul, mul_smul, ← eu,
    inv_smul_smul, ev, smul_inv_smul]

include ha path in
theorem reflection_iff [FaithfulSMul G (Fin n)] (hl : T.LocalData) (s : G) :
    T.Reflection (fun j => s • j) ↔ IsReflection a s := by
  constructor
  · intro h
    obtain ⟨u, hu, e⟩ := reflection_path a ha path hl h
    refine ⟨c, u, hu, ?_⟩
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Fin n)
    intro x
    rw [mul_smul, mul_smul, ha, e, smul_inv_smul]
  · rintro ⟨i, g, hg, rfl⟩
    exact reflection_of_conjugate hl a ha i hg

end Liu1912.Table
