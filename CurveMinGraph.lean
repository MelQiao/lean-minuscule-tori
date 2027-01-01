module

public import CurveMinTable

/-! Small certificates for the diagram automorphisms in Set-up 19.1.
The E₆ test follows the edges, so it does not enumerate all six-tuples. -/

@[expose] public section
namespace Liu1912.Table

set_option synthInstance.maxSize 1024 in
theorem E6_graph (p : Fin 6 → Fin 6) (hi : Function.Injective p)
    (hc : ∀ i j, E6.table.entry (p i) (p j) = E6.table.entry i j) :
    (∀ i, p i = i) ∨ (∀ i, p i = E6.table.perm i) := by
  have test : ∀ a b : Fin 6, E6.table.entry a b = -1 →
      ∀ c, c ≠ a → E6.table.entry b c = -1 →
      ∀ d, d ≠ b → E6.table.entry c d = -1 →
      ∀ e, e ≠ b → e ≠ d → E6.table.entry c e = -1 →
      ∀ f, f ≠ c → E6.table.entry e f = -1 →
      (∀ i, #v[a,d,b,c,e,f].get i = i) ∨
      (∀ i, #v[a,d,b,c,e,f].get i = E6.table.perm i) := by decide +kernel
  have hv : p = #v[p 0, p 1, p 2, p 3, p 4, p 5].get := by
    funext i
    revert i
    simp only [Fin.forall_fin_succ]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j => Fin.elim0 j⟩
  rw [hv]
  exact test (p 0) (p 2) ((hc 0 2).trans (by decide +kernel))
    (p 3) (hi.ne (by decide)) ((hc 2 3).trans (by decide +kernel))
    (p 1) (hi.ne (by decide)) ((hc 3 1).trans (by decide +kernel))
    (p 4) (hi.ne (by decide)) (hi.ne (by decide)) ((hc 3 4).trans (by decide +kernel))
    (p 5) (hi.ne (by decide)) ((hc 4 5).trans (by decide +kernel))

theorem D4_graph :
    ∀ p : Fin 4 → Fin 4, (∀ i j, D4.table.entry (p i) (p j) = D4.table.entry i j) →
    (∀ i, p (p (p i)) = i) →
    (∀ i, p i = i) ∨ (∀ i, p i = D4.table.perm i) ∨
      (∀ i, p (p i) = D4.table.perm i) := by decide +kernel

theorem D4_flip :
    ∀ p : Fin 4 → Fin 4, (∀ i j, D4.table.entry (p i) (p j) = D4.table.entry i j) →
    (∀ i, p (p i) = i) →
    (∀ i, p i = i) ∨ (∀ i, p i = #v[0,1,3,2].get i) ∨
      (∀ i, D4.table.perm (p i) = #v[0,1,3,2].get i) ∨
      (∀ i, D4.table.perm (D4.table.perm (p i)) = #v[0,1,3,2].get i) := by decide +kernel

end Liu1912.Table
