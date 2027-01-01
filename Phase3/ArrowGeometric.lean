module

public import ArrowSpecialize
public import TargetLocal

/-! The product on the actual stabilizer, tested against all
characters after extension to Ω. The same point works for all characters. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target CurveGlobal CurveWeilBase WithConv Coalgebra Quadratic
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F H E S A M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup M]
  (W : Model F S E)
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)
  [IsCocomm F A] {n : ℕ} (u : Fin n → E →ₐ[F] H) (f : Fin n → M →+ ℤ)
  (μ : A →ₐ[F] S) (hμ : Over W e u f μ)
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) {D : Type} [Field D] [Algebra F D]

def image (q : S →ₐ[F] D) : C.Local D :=
  Additive.ofMul (C.includePoint D (toConv (q.comp μ)))

omit [IsCocomm F A] in
theorem image_point (q : S →ₐ[F] D) :
    (C.includePoint D).symm (image μ C q).toMul = toConv (q.comp μ) :=
  (C.includePoint D).symm_apply_apply _

omit [IsCocomm F A] in
theorem image_rational (q : S →ₐ[F] D) :
    points D _ (C.rational D (image μ C q)) = AlgHom.liftEquiv F D A D (q.comp μ) := by
  change AlgHom.liftEquiv F D A D ((C.includePoint D).symm (image μ C q).toMul).ofConv = _
  rw [image_point]

variable
  [Algebra F L] (v : H →ₐ[F] L) [Algebra D L] [IsScalarTower F D L]
  (σ : Fin n → D ⊗[F] E →ₐ[D] L)
  (hs : ∀ j a b, σ j (a ⊗ₜ[F] b) = algebraMap D L a * v (u j b))
  {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra D Ω] [Algebra L Ω]
  [IsScalarTower F D Ω] [IsScalarTower F L Ω] [IsScalarTower D L Ω]

omit [IsCocomm F A] in
theorem geometric_read (q : S →ₐ[F] D) (x : M) :
    C.geometricPoint D (image μ C q)
        (specialize ((IsScalarTower.toAlgHom F L Ω).comp v) e (.single x 1)) =
      algebraMap L Ω (extendToL (q.comp μ) (specialize v e (.single x 1))) := by
  rw [specialize_mon, specialize_mon, Centralizer.geometricPoint, image_point]
  generalize e (.single x 1) = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, map_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.liftEquiv_tmul, extendToL,
      Algebra.TensorProduct.map_tmul, AlgHom.liftEquiv_tmul, smul_eq_mul, smul_eq_mul, map_mul]
    change algebraMap L Ω (v a) * algebraMap D Ω (q (μ b)) = _
    rw [IsScalarTower.algebraMap_apply D L Ω]
    rfl

/-- A single exponent vector determines each geometric character,
independently of the local representative. -/
def ReadsAll (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra D Ω] [Algebra L Ω]
    [IsScalarTower F D Ω] [IsScalarTower F L Ω] : Prop :=
  ∀ χ : Character Ω (Ω ⊗[F] A), ∃! x : M,
    power (specialize ((IsScalarTower.toAlgHom F L Ω).comp v) e) x = χ ∧
      ∀ q : S →ₐ[F] D, C.geometricPoint D (image μ C q) (χ (.single 1 1)) =
        algebraMap L Ω ((∏ j, (factor W σ q j).toMul ^ f j x : Lˣ).val)

include hs hμ in
theorem reads_all : ReadsAll W e f μ C v σ Ω := by
  intro χ
  obtain ⟨x, rfl⟩ := (power_bijective (specialize ((IsScalarTower.toAlgHom F L Ω).comp v) e)).2 χ
  refine ⟨x, ⟨rfl, ?_⟩, fun y hy => (power_bijective _).1 hy.1⟩
  intro q
  rw [power_generator, geometric_read]
  change algebraMap L Ω (extendToL (q.comp μ) (specialize v e (mon M x))) = _
  rw [local_read W e u f μ hμ v σ hs, toMul_sum]
  simp only [toMul_zsmul]

end Liu1912.Arrow
