module

public import CurvePrincipalEF

/-! The positive-degree complement in Set-up 19.1(b)(i).
The proof includes the rank of the image of the lowering operator. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
    {h e f : L} (he : ⁅h, e⁆ = e) (hf : ⁅h, f⁆ = -f)
    (hef : ⁅e, f⁆ = (2 : ℂ) • h)

variable [Module.Finite ℂ L]

abbrev grade (h : L) (j : ℕ) : Submodule ℂ L :=
  (ad ℂ L h).eigenspace (j : ℂ)

include he hf hef in
theorem ef_surjective (j : ℕ) (v : L) (hv : v ∈ grade h (j + 1)) :
    ∃ x ∈ grade h (j + 1), ⁅e, ⁅f, x⁆⁆ = v := by
  let EF : grade h (j + 1) →ₗ[ℂ] grade h (j + 1) :=
    ((ad ℂ L e).comp (ad ℂ L f)).restrict fun x hx =>
      Module.End.mem_eigenspace_iff.mpr
        (grade_up he (grade_down hf (Module.End.mem_eigenspace_iff.mp hx)))
  have inj : Function.Injective EF := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (ef_zero he hef (Nat.succ_pos j)
      (Module.End.mem_eigenspace_iff.mp x.property) (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp inj ⟨v, hv⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

include he hf hef in
theorem grade_complement (j : ℕ) :
    let U := grade h j ⊓ (ad ℂ L e).ker
    let V := (grade h (j + 1)).map (ad ℂ L f)
    U ⊔ V = grade h j ∧ Disjoint U V ∧
    finrank ℂ (grade h j) = finrank ℂ (grade h (j + 1)) + finrank ℂ U := by
  intro U V
  have down : V ≤ grade h j := by
    rintro _ ⟨v, hv, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (grade_down hf (Module.End.mem_eigenspace_iff.mp hv))
  have sum : U ⊔ V = grade h j := by
    refine le_antisymm (sup_le inf_le_left down) fun v hv => ?_
    have ev : ⁅e, v⁆ ∈ grade h (j + 1) :=
      Module.End.mem_eigenspace_iff.mpr (grade_up he (Module.End.mem_eigenspace_iff.mp hv))
    obtain ⟨x, hx, eq⟩ := ef_surjective he hf hef j _ ev
    have low : ⁅f, x⁆ ∈ V := ⟨x, hx, rfl⟩
    refine Submodule.mem_sup.mpr
      ⟨v - ⁅f, x⁆, ⟨Submodule.sub_mem _ hv (down low), ?_⟩, _, low, sub_add_cancel _ _⟩
    change ⁅e, v - ⁅f, x⁆⁆ = 0
    rw [lie_sub, eq, sub_self]
  have disj : Disjoint U V := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨_, kill⟩ ⟨v, hv, rfl⟩
    have eq := ef_zero he hef (Nat.succ_pos j) (Module.End.mem_eigenspace_iff.mp hv) kill
    rw [eq, map_zero]
  have inj : Function.Injective ((ad ℂ L f).domRestrict (grade h (j + 1))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    refine ef_zero he hef (Nat.succ_pos j) (Module.End.mem_eigenspace_iff.mp x.property) ?_
    change ⁅f, x.val⁆ = 0 at hx
    rw [hx, lie_zero]
  have rank : finrank ℂ V = finrank ℂ (grade h (j + 1)) := by
    rw [← LinearMap.finrank_range_of_inj inj, LinearMap.range_domRestrict]
  refine ⟨sum, disj, ?_⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [sum, disj.eq_bot, finrank_bot, add_zero, rank, add_comm] at eq
  exact eq

end Liu1912.Cartan.Based.Principal

