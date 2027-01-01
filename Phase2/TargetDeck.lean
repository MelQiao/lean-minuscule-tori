module

public import TargetLattice
public import TargetCharacters

/-! Compare the two pullbacks of the isomorphism of Construction 19.3(3).
Equality of the cocharacters indexed by the same quotient point forces
the transition on every character. No action on the character ring is input. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra Bialgebra Quadratic Branch
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {M : Type} [AddCommGroup M] {n r : ℕ} [NeZero n] {k : ℤ}
  {T : Table n r k} (q : M ≃+ characters T)
  {A : Type} [CommRing A] [Bialgebra L A]
  (e e' : AddMonoidAlgebra L M ≃ₐc[L] A)

/-- The contravariant map of the cocharacter ζ ∘ λ. -/
def axis (f : M →+ ℤ) : A →ₐc[L] AddMonoidAlgebra L ℤ :=
  (AddMonoidAlgebra.mapDomainBialgHom L f).comp e.symm.toBialgHom

theorem axis_mon (f : M →+ ℤ) (x : M) :
    axis e f (e (mon M x)) = mon ℤ (f x) := by
  change AddMonoidAlgebra.mapDomainBialgHom L f (e.symm (e (.single x 1))) = _
  rw [e.symm_apply_apply, AddMonoidAlgebra.mapDomainBialgHom_single]
  rfl

def reindex : AddMonoidAlgebra L (characters T) ≃ₐc[L] A :=
  (AddMonoidAlgebra.domCongrBialgEquiv L L q.symm).trans e

theorem reindex_mon (χ : characters T) :
    reindex q e (mon _ χ) = e (mon M (q.symm χ)) :=
  congrArg e (AddMonoidAlgebra.domCongr_single (R := L) q.symm χ (1 : L))

/-- Every change of point covered by a relabelling is detected on characters. -/
theorem transition (f : Fin n → M →+ ℤ) (pair : ∀ i x, f i x = evaluate i (q x))
    (s : Fin n → Fin n) (same : ∀ i, axis e' (f (s i)) = axis e (f i))
    (χ η : characters T) (hη : ∀ i, evaluate i η = evaluate (s i) χ) :
    reindex q e' (mon _ χ) = reindex q e (mon _ η) := by
  rw [reindex_mon, reindex_mon]
  let x := q.symm χ
  obtain ⟨y, hy⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp
    (((AddMonoidAlgebra.isGroupLikeElem_single_one (R := L) (A := L) x).map e').map e.symm)
  have he : e (mon M y) = e' (mon M x) :=
    (congrArg e hy).trans (e.apply_symm_apply _)
  have hy' : q y = η := by
    apply char_ext
    intro i
    have ht : mon ℤ (f i y) = mon ℤ (f (s i) x) := by
      rw [← axis_mon e (f i), he, ← same, axis_mon]
    have hf := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := L))
      (a₁ := f i y) (a₂ := f (s i) x) ht
    rw [← pair, hη, hf, pair, q.apply_symm_apply]
  rw [← hy', q.symm_apply_apply]
  exact he.symm

end Liu1912.Target
