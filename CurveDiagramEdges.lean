module

public import CurveRootConjugate
public import CurveMinRoots

/-! Finite paths for the two diagrams. The comparison is made on
Cartan integers, independently of any faithfulness on labels. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {n r : ℕ} [NeZero n] {m : ℤ} (T : Table n r m)

def EdgePaths (c : Fin r) (ht : Fin r → ℕ) : Prop :=
  ∀ i, i ≠ c → ∃ j, ht j < ht i ∧
    row (T.adj i) i (axis 1 j) = -1 ∧ row (T.adj j) j (axis 1 i) = -1

theorem graph_D4 : EdgePaths D4.table 1 (#v[1, 0, 1, 1].get) := by
  unfold EdgePaths
  decide +kernel

theorem graph_E6 : EdgePaths E6.table 3 (#v[2, 1, 1, 0, 1, 2].get) := by
  unfold EdgePaths
  decide +kernel

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsCrystallographic] (B : P.Base) (ι : Fin r ≃ B.support)

theorem to_edges (e : Xmin.Numbered B ι T) {c : Fin r} {ht : Fin r → ℕ}
    (h : EdgePaths T c ht) : ConnectedEdges B ι c ht := by
  intro i hi
  obtain ⟨j, hj, h₁, h₂⟩ := h i hi
  exact ⟨j, hj, (e i j).trans h₁, (e j i).trans h₂⟩

end Liu1912.Cartan.Based
