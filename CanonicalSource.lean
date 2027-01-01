module

public import SheetSplit
public import WeilChart

/-! Canonical source chart on the punctured disc in Proposition 19.13. -/

@[expose] public section
noncomputable section
namespace Liu1912.LocalFactors.Cover
open Quadratic FreeAbelianGroup TensorProduct
variable {R : Type} [CommRing R] [Algebra K R]
variable {Y : Type} {F : Y → Type} [∀ y, Field (F y)] [∀ y, Algebra K (F y)]
variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} {b : Branch B}
variable (C : Cover b F) (W : Weil R (∀ y, F y))

theorem sheet_projection (j : Fin n) : Weil.sheet C.split j = C.projection j := by
  apply AlgHom.ext
  intro a
  exact (C.split_tmul 1 a j).trans (one_mul _)

theorem coordinate_action (j : Fin n) :
    tau R (W.coordinate (C.projection j)).val =
      (W.coordinate (C.projection (b.s j))).val := by
  suffices ∀ z : (∀ y, F y) ⊗[K] R,
      tau R (Algebra.TensorProduct.map (C.projection j) (AlgHom.id K R) z) =
      Algebra.TensorProduct.map (C.projection (b.s j)) (AlgHom.id K R) z from
    this W.universal.val
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add]
  | tmul a x =>
    have he : C.projection (b.s j) a = twist (C.projection j a) := C.action j a
    rw [Algebra.TensorProduct.map_tmul, tau_pure, Algebra.TensorProduct.map_tmul, he]

omit [NeZero n] in
theorem extend_action {D : Type} [CommRing D] (σ : D →+* D)
    (f : Weil.LaurentRing (Fin n) →+* D) (s : Fin n → Fin n)
    (h : ∀ j, σ (f (mon _ (of j))) = f (mon _ (of (s j)))) (m : Words (Fin n)) :
    σ (f (mon _ m)) = f (mon _ (FreeAbelianGroup.map s m)) := by
  have H := on_letters (Weil.onWords (I := Fin n) f |>.comp (FreeAbelianGroup.map s))
    (Weil.onWords (σ.comp f)) (by
      intro j
      rw [AddMonoidHom.comp_apply, map_of_apply]
      exact Additive.ext (Units.ext (h j).symm)) m
  exact congrArg (fun x : Additive Dˣ => x.toMul.val) H.symm

attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring in
set_option maxHeartbeats 440000 in
theorem canonical :
    ∃ S : Source b R, C.Standard W S := by
  obtain ⟨f, hf⟩ := W.is_chart C.split
  have hz (j) : f (mon _ (of j)) = (W.coordinate (C.projection j)).val := by
    rw [hf, Weil.coordinates, sheet_projection]
  refine ⟨⟨f, extend_action (D := Split R) (tau R).toRingHom f.toAlgHom.toRingHom b.s ?_⟩, hz⟩
  intro j
  change tau R (f (mon _ (of j))) = f (mon _ (of (b.s j)))
  rw [hz, hz, coordinate_action]

def source : Source b R := (C.canonical W).choose

theorem normalized : C.Standard W (C.source W) := (C.canonical W).choose_spec

/-- Changing the representing algebra or its universal point cannot change the
tuple attached to a fixed unit of the original finite algebra. -/
theorem representative {S : Source b R} (h : C.Standard W S) (a : (∀ y, F y)ˣ) :
    S.tuple (W.points.symm a) = C.tuple a := by
  rw [C.standard_tuple W h, Equiv.apply_symm_apply]

theorem no_shift {S : Source b R} (h : C.Standard W S) (a : (∀ y, F y)ˣ)
    (j : Fin n) (z : U) (hz : z ≠ 0) :
    S.tuple (W.points.symm a) j ≠ z + C.tuple a j := by
  rw [C.representative W h]
  intro eq
  exact hz (add_right_cancel (eq.symm.trans (zero_add _).symm))

theorem source_order (p : R →ₐ[K] K) (j : Fin n) :
    ord ((C.source W).tuple p j) = b.pullOrder (C.div (W.points p)) j := by
  rw [C.standard_tuple W (C.normalized W), pull_order]

theorem source_induced {A P : Type} [CommRing A] [Algebra K A] [AddCommGroup P]
    {T : AffineTorus b A P} (M : Transfer T (C.source W))
    (ψ : b.Div →+ (P ⧸ T.integral)) (hψ : M.Induces ψ) (p : R →ₐ[K] K) :
    ψ (C.div (W.points p)) = QuotientAddGroup.mk' T.integral (M.onPoints p) :=
  C.induced W (C.normalized W) M ψ hψ p

end Liu1912.LocalFactors.Cover
