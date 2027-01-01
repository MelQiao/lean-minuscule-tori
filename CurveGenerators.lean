module

public import CurveDiagram
public import Mathlib.GroupTheory.OrderOfElement

/-! The simple and diagram generators suffice. Faithfulness on the
weight labels follows from faithfulness on the lattice in the same
coordinates: differences of labels give the scaled simple basis. -/

@[expose] public section
namespace Liu1912.Table
open FreeAbelianGroup

variable {n r : ℕ} [NeZero n] {k : ℤ} (T : Table n r k)
    {G : Type} [Group G] [MulAction G (Fin n)]

theorem faithful_of_lattice (A : G → ((Fin r → ℤ) →+ (Fin r → ℤ)))
    (hi : Function.Injective A) (ha : ∀ g j, A g (T.wt j) = T.wt (g • j)) :
    FaithfulSMul G (Fin n) := by
  constructor
  intro g h he
  apply hi
  have eq : (A g).comp T.data.root = (A h).comp T.data.root := by
    apply AddMonoidHom.ext
    apply on_letters
    intro i
    change A g (lift (fun i => T.wt (T.base i) - T.wt (T.s i (T.base i))) (of i)) =
      A h (lift (fun i => T.wt (T.base i) - T.wt (T.s i (T.base i))) (of i))
    simp only [lift_apply_of, map_sub, ha, he]
  apply AddMonoidHom.ext
  intro v
  obtain ⟨m, hm⟩ := T.scaled v
  have e : A g (T.data.root m) = A h (T.data.root m) := DFunLike.congr_fun eq m
  rw [hm, map_zsmul, map_zsmul] at e
  funext i
  apply (Int.mul_eq_mul_left_iff T.nonzero).mp
  simpa only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id] using congrFun e i

variable [Finite G] (a : Fin r → G) (d e : G) (extra : Fin n → Fin n)
    (gen : Subgroup.closure (Set.range a ∪ {d, e}) = ⊤)
    (ha : ∀ i j, a i • j = T.s i j)
    (hd : ∀ j, d • j = T.d j) (he : ∀ j, e • j = extra j)

include gen ha hd he in
theorem move_of_generators (g : G) : T.Move extra (fun j => g • j) := by
  have hg : g ∈ Submonoid.closure (Set.range a ∪ {d, e}) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, gen]
    exact Subgroup.mem_top g
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | rfl | rfl
    · simp only [ha]
      exact Move.simple i
    · simp only [hd]
      exact Move.diagram
    · simp only [he]
      exact Move.other
  | one =>
    simp only [one_smul]
    exact Move.one
  | mul x y _ _ hx hy =>
    simp only [mul_smul]
    exact Move.mul hx hy

end Liu1912.Table
