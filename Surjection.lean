module

public import Frames

/-! Proposition 19.13, p. 287. The basis gives an equivariant section
on points. Only after that step do we pass to the divisor quotient. -/

@[expose] public section
namespace Liu1912
open FreeAbelianGroup
variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k}

namespace Frame
open Branch

def project {s : Fin n → Fin n} (F : Frame B s) (x : Fin n) : characters B :=
  ∑ i, if F.e i = x then F.d i else 0

theorem project_act (b : Branch B) (F : Frame B b.s) (x : Fin n) :
    F.project (b.s x) = b.act (F.project x) := by
  apply char_ext
  intro y
  rw [act_eval, project, project, ← Equiv.sum_comp (F.invol.toPerm F.t)
    (fun i => if F.e i = b.s x then F.d i else 0), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change evaluate y (if F.e (F.t i) = b.s x then F.d (F.t i) else 0) = _
  simp only [← F.perm, ← perm_dual b, b.inv.injective.eq_iff]
  split <;> simp [act_eval]

theorem reproduce {s : Fin n → Fin n} (F : Frame B s) (χ : characters B) :
    ∑ x, evaluate x χ • F.project x = χ := by
  unfold project
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simpa using F.expand χ

variable {U : Type} [AddCommGroup U] (b : Branch B) (D : Disc U)

/-- Right inverse on rational points in splitting coordinates. -/
def sectionMap (F : Frame B b.s) : b.torus D →+ (Fin n → U) :=
  AddMonoidHom.mk' (fun a x => a.val (F.project x)) (by intro _ _; rfl)

theorem section_equivariant (F : Frame B b.s) (a : b.torus D) (x : Fin n) :
    sectionMap b D F a (b.s x) = D.sigma (sectionMap b D F a x) := by
  change a.val (F.project (b.s x)) = D.sigma (a.val (F.project x))
  rw [project_act, a.property]

theorem section_product (F : Frame B b.s) (a : b.torus D) :
    b.product D (sectionMap b D F a) (section_equivariant b D F a) = a := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro χ
  change (∑ x, evaluate x χ • a.val (F.project x)) = a.val χ
  have h := congrArg a.val (F.reproduce χ)
  simpa only [map_sum, map_zsmul] using h

end Frame

namespace Branch
open Quadratic

theorem psi_surjective (b : Branch B) (F : Frame B b.s) :
    Function.Surjective (b.psi disc) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (b.orders disc).ker q
  obtain ⟨d, ⟨_, hd⟩, _⟩ := divisor b (Frame.sectionMap b disc F a)
    (Frame.section_equivariant b disc F a)
  rw [Frame.section_product] at hd
  exact ⟨d, hd.symm⟩

end Branch

theorem D4.surjective (b : Branch D4.table) : Function.Surjective (b.psi Quadratic.disc) := by
  obtain ⟨F⟩ := Frame.all b Frame.D4Frame
  exact b.psi_surjective F

theorem E6.surjective (b : Branch E6.table) : Function.Surjective (b.psi Quadratic.disc) := by
  obtain ⟨F⟩ := Frame.all b Frame.E6Frame
  exact b.psi_surjective F

end Liu1912
