module

public import Surjection

/-! The split unramified branch of Proposition 19.13, Step 2.
L here denotes the base Laurent field itself. There is no quadratic pullback. -/

@[expose] public section
noncomputable section
namespace Liu1912
open FreeAbelianGroup Branch Quadratic
namespace Unramified
variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} {s : Fin n → Fin n}

variable {V : Type} [AddCommGroup V] (D : Disc V)

abbrev Torus (V : Type) [AddCommGroup V] (B : Table n r k) := characters B →+ V

def orders (B : Table n r k) : Torus V B →+ (characters B → ℤ) :=
  AddMonoidHom.mk' (fun a χ => D.ord (a χ)) (by
    intro a d; funext χ; exact map_add D.ord _ _)

abbrev Q (B : Table n r k) := Torus V B ⧸ (orders D B).ker

def product (B : Table n r k) (f : Fin n → V) : Torus V B :=
  AddMonoidHom.mk' (fun χ => ∑ j, evaluate j χ • f j) (by
    intro χ η
    simp only [map_add, add_smul, Finset.sum_add_distrib])

theorem section_product (F : Frame B s) (a : Torus V B) :
    product B (fun j => a (F.project j)) = a := by
  apply AddMonoidHom.ext
  intro χ
  change (∑ j, evaluate j χ • a (F.project j)) = a χ
  simpa only [map_sum, map_zsmul] using congrArg a (F.reproduce χ)

def representative (B : Table n r k) : Words (Fin n) →+ Torus V B :=
  lift (fun j => AddMonoidHom.mk' (fun χ : characters B => evaluate j χ • D.u) (by
    intro χ η
    rw [map_add, add_smul]))

def psi (B : Table n r k) : Words (Fin n) →+ Q D B :=
  (QuotientAddGroup.mk' (orders D B).ker).comp (representative D B)

theorem valuation (m : Words (Fin n)) (χ : characters B) :
    orders D B (representative D B m) χ = χ.val m := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of j =>
    rw [representative, lift_apply_of]
    change D.ord (χ.val (of j) • D.u) = _
    rw [map_zsmul, show D.ord D.u = 1 from D.uniformizer]
    simp
  | neg x ih => simp only [map_neg, Pi.neg_apply, ih]
  | add x y ih jh => simp only [map_add, Pi.add_apply, ih, jh]

theorem kernel (B : Table n r k) : (psi D B).ker = B.data.rel := by
  apply SetLike.ext
  intro m
  change psi D B m = 0 ↔ B.data.value m = 0
  rw [psi, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_ker, funext_iff, ← separate]
  simp only [valuation, Pi.zero_apply]

theorem descent (B : Table n r k) (f : Fin n → V) :
    psi D B (∑ j, D.ord (f j) • of j) = QuotientAddGroup.mk' (orders D B).ker (product B f) := by
  rw [psi, AddMonoidHom.comp_apply, ← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  funext χ
  rw [valuation]
  change _ = D.ord (∑ j, χ.val (of j) • f j)
  simp only [map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]

theorem surjective (F : Frame B s) : Function.Surjective (psi D B) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (orders D B).ker q
  refine ⟨_, (descent D B (fun j => a (F.project j))).trans ?_⟩
  rw [section_product]

theorem d4 : Function.Surjective (psi disc D4.table) := surjective disc (Frame.D4Frame 0)

theorem e6 : Function.Surjective (psi disc E6.table) := surjective disc (Frame.E6Frame 0)

end Unramified
end Liu1912
