module

public import CurveReflection

/-! Conjugating a root reflection by the full group in Set-up 19.1,
including the extra transposition for D₄ with diagram group S₃. -/

@[expose] public section
namespace Liu1912.Table

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}

def Diagram (T : Table n r k) (d : Fin n → Fin n) : Prop :=
  ∀ i, ∃ j, ∀ x, d (T.s i x) = T.s j (d x)

theorem Diagram.transport {u w : Fin n → Fin n} (h : T.Diagram u) (hw : T.Reflection w) :
    ∃ v, T.Reflection v ∧ ∀ x, u (w x) = v (u x) := by
  induction hw with
  | simple i =>
    obtain ⟨j, hj⟩ := h i
    exact ⟨_, Reflection.simple j, hj⟩
  | @conj i w _ ih =>
    obtain ⟨j, hj⟩ := h i
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨_, Reflection.conj j hv, fun x => ?_⟩
    simp only [Function.comp_apply, hj, he]

variable (hl : T.LocalData) {extra u : Fin n → Fin n} (he : T.Diagram extra)

include hl he in
theorem Move.transport (hu : T.Move extra u) {w : Fin n → Fin n} (hw : T.Reflection w) :
    ∃ v, T.Reflection v ∧ ∀ x, u (w x) = v (u x) := by
  induction hu generalizing w with
  | one => exact ⟨_, hw, fun _ => rfl⟩
  | simple i =>
    exact ⟨_, Reflection.conj i hw, fun x => by simp only [Function.comp_apply, hl.invol]⟩
  | diagram => exact Diagram.transport (fun i => ⟨T.perm i, T.conjugate i⟩) hw
  | other => exact he.transport hw
  | mul _ _ h₁ h₂ =>
    obtain ⟨_, ha, ea⟩ := h₂ hw
    obtain ⟨_, hb, eb⟩ := h₁ ha
    exact ⟨_, hb, fun x => by rw [Function.comp_apply, ea, eb, Function.comp_apply]⟩

theorem diagram_id (T : Table n r k) : T.Diagram id := fun i => ⟨i, fun _ => rfl⟩

theorem triality_transposition : D4.table.Diagram D4.swap := by
  intro i
  exact ⟨(#v[0, 1, 3, 2].get : Fin 4 → Fin 4) i, by
    revert i
    decide +kernel⟩

variable {G : Type} [Group G] [MulAction G (Fin n)]

include hl he in
theorem move_reflection (g s : G) (hg : T.Move extra (fun j => g • j))
    (hs : T.Reflection (fun j => s • j)) :
    T.Reflection (fun j => (g * s * g⁻¹) • j) := by
  obtain ⟨v, hv, h⟩ := Move.transport hl he hg hs
  have eq : (fun j : Fin n => (g * s * g⁻¹) • j) = v := by
    funext j
    rw [mul_smul, mul_smul, h, smul_inv_smul]
  rwa [eq]

theorem nontrivial_reflection (hl : T.LocalData) {s : G}
    (h : T.Reflection (fun j => s • j)) : s ≠ 1 := by
  obtain ⟨i, hi⟩ := Fibre.Affine.reflection_moves (⟨hl, _, h⟩ : Branch T)
  intro e
  exact hi (show s • i = i by rw [e, one_smul])

end Liu1912.Table
