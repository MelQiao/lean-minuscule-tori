module

public import Mathlib.Algebra.Lie.Basis.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Basic.Complex.Basic

/-! Exponentiation of the grading on a generated Lie algebra. It
is enough to know the scaling on simple root vectors. Brackets add
degrees and distinct eigenspaces of ad(h) are independent. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

def joint (h : L) (g : L ≃ₗ[ℂ] L) (z : ℂˣ) : Set L :=
  {v | ∃ n : ℤ, ⁅h, v⁆ = (n : ℂ) • v ∧ g v = (z.val ^ n) • v}

variable {h : L} {g : L ≃ₗ[ℂ] L} {z : ℂˣ}
    (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆)

include hg in
theorem joint_lie {x y : L} (hx : x ∈ joint h g z) (hy : y ∈ joint h g z) :
    ⁅x, y⁆ ∈ joint h g z := by
  obtain ⟨m, hm, hm'⟩ := hx
  obtain ⟨n, hn, hn'⟩ := hy
  refine ⟨m + n, ?_, ?_⟩
  · rw [leibniz_lie, hm, hn, smul_lie, lie_smul, Int.cast_add, add_smul]
  · rw [hg, hm', hn', smul_lie, lie_smul, smul_smul, zpow_add₀ z.ne_zero]

include hg in
theorem joint_closed {x y : L} (hx : x ∈ Submodule.span ℂ (joint h g z))
    (hy : y ∈ Submodule.span ℂ (joint h g z)) : ⁅x, y⁆ ∈ Submodule.span ℂ (joint h g z) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ i j => rw [add_lie]; exact Submodule.add_mem _ i j
  | smul c x _ i => rw [smul_lie]; exact Submodule.smul_mem _ _ i
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add x y _ _ i j => rw [lie_add]; exact Submodule.add_mem _ i j
    | smul c x _ i => rw [lie_smul]; exact Submodule.smul_mem _ _ i
    | mem y hy => exact Submodule.subset_span (joint_lie hg hx hy)

theorem joint_action {n : ℤ} {v : L} (hv : v ∈ Submodule.span ℂ (joint h g z))
    (e : ⁅h, v⁆ = (n : ℂ) • v) : g v = z.val ^ n • v := by
  let E : ℤ → Submodule ℂ L := fun i => (ad ℂ L h).eigenspace (i : ℂ)
  let S := E n ⊓ Module.End.eigenspace g.toLinearMap (z.val ^ n)
  let T := ⨆ i ∈ ({n}ᶜ : Set ℤ), E i
  have hd : Disjoint (E n) T :=
    ((ad ℂ L h).eigenspaces_iSupIndep.comp (Int.cast_injective (α := ℂ))).disjoint_biSup
      (by simp : n ∉ ({n}ᶜ : Set ℤ))
  have le : Submodule.span ℂ (joint h g z) ≤ S ⊔ T := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, hx⟩
    have h₀ : x ∈ E i := Module.End.mem_eigenspace_iff.mpr hi
    by_cases he : i = n
    · subst i
      exact Submodule.mem_sup_left ⟨h₀, Module.End.mem_eigenspace_iff.mpr hx⟩
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i
        (Submodule.mem_iSup_of_mem (show i ∈ ({n}ᶜ : Set ℤ) from he) h₀))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (le hv)
  have he : v ∈ E n := Module.End.mem_eigenspace_iff.mpr e
  have eb : b ∈ E n := by
    rw [show b = v - a by rw [← hab, add_sub_cancel_left]]
    exact (E n).sub_mem he ha.1
  rw [Submodule.disjoint_def.mp hd b eb hb, add_zero] at hab
  subst v
  exact Module.End.mem_eigenspace_iff.mp ha.2

include hg in
theorem generated_action {I : Type} [Finite I] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis I H)
    (hp : ∀ i, ⁅h, b.e i⁆ = b.e i) (hm : ∀ i, ⁅h, b.f i⁆ = -b.f i)
    (ep : ∀ i, g (b.e i) = z.val • b.e i)
    (em : ∀ i, g (b.f i) = (z⁻¹ : ℂˣ).val • b.f i)
    {n : ℤ} {v : L} (e : ⁅h, v⁆ = (n : ℂ) • v) : g v = z.val ^ n • v := by
  apply joint_action _ e
  clear e
  have hv : v ∈ LieSubalgebra.lieSpan ℂ L (Set.range b.e ∪ Set.range b.f) := by
    rw [b.span_ef]
    exact LieSubalgebra.mem_top _
  induction hv using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    apply Submodule.subset_span
    rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, by simp [hp], by simp [ep]⟩
    · exact ⟨-1, by simp [hm], by simp [em]⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ x y => exact Submodule.add_mem _ x y
  | smul _ _ _ x => exact Submodule.smul_mem _ _ x
  | lie _ _ _ _ x y => exact joint_closed hg x y

end Liu1912.Cartan.Based.Principal
