module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.FreeAction
open scoped TensorProduct

variable (A : Type) {B W : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group W] [MulSemiringAction W B] [SMulCommClass W A B]

/-- Restriction to the graph indexed by w. -/
def graph (w : W) : B ⊗[A] B →ₐ[A] B :=
  Algebra.TensorProduct.lift (AlgHom.id _ _) (MulSemiringAction.toAlgHom A B w)
    (fun _ _ => Commute.all _ _)

theorem graph_tmul (w : W) (a b : B) :
    graph A w (a ⊗ₜ[A] b) = a * (w • b) := rfl

theorem graph_one (z : B ⊗[A] B) :
    graph A (1 : W) z = Algebra.TensorProduct.lmul' A z := by
  induction z with
  | tmul a b => rw [graph_tmul, one_smul, Algebra.TensorProduct.lmul'_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- The difference ideal condition makes distinct graphs comaximal. -/
theorem graph_coprime
    (free : ∀ w : W, w ≠ 1 → Ideal.span (Set.range fun x : B => w • x - x) = ⊤) :
    Pairwise (Function.onFun IsCoprime (fun w : W => RingHom.ker (graph A (B := B) w))) := by
  intro i j hij
  rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
  let I : Ideal (B ⊗[A] B) := RingHom.ker (graph A i) ⊔ RingHom.ker (graph A j)
  let L : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  have h : Ideal.span (Set.range fun x : B => (i * j⁻¹) • x - x) ≤ I.comap L := by
    rw [Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    change L ((i * j⁻¹) • x - x) ∈ I
    rw [map_sub]
    change ((i * j⁻¹) • x) ⊗ₜ[A] (1 : B) - x ⊗ₜ[A] (1 : B) ∈ I
    let t := (1 : B) ⊗ₜ[A] (j⁻¹ • x)
    refine Submodule.mem_sup.mpr ⟨((i * j⁻¹) • x) ⊗ₜ[A] (1 : B) - t, ?_,
      t - x ⊗ₜ[A] (1 : B), ?_, sub_add_sub_cancel ..⟩
    · simp [RingHom.mem_ker, graph_tmul, t, mul_smul]
    · simp [RingHom.mem_ker, graph_tmul, t]
  rw [free _ (fun eq => hij (mul_inv_eq_one.mp eq)), top_le_iff] at h
  have h1 := (Ideal.eq_top_iff_one _).mp h
  rw [Ideal.mem_comap, map_one] at h1
  exact (Ideal.eq_top_iff_one _).mpr h1

theorem graph_surjective [Finite W]
    (free : ∀ w : W, w ≠ 1 → Ideal.span (Set.range fun x : B => w • x - x) = ⊤)
    (f : W → B) : ∃ z : B ⊗[A] B, ∀ w, graph A w z = f w := by
  obtain ⟨z, hz⟩ := Ideal.exists_forall_sub_mem_ideal (graph_coprime A free)
    (fun w => f w ⊗ₜ[A] (1 : B))
  refine ⟨z, fun w => ?_⟩
  simpa [RingHom.mem_ker, graph_tmul, sub_eq_zero] using hz w

section
variable [Fintype W]

/-- The orbit sum as an A-linear map, without division by the group order. -/
theorem exists_trace [Algebra.IsInvariant A B W] (inj : Function.Injective (algebraMap A B)) :
    ∃ T : B →ₗ[A] A, ∀ x, algebraMap A B (T x) = ∑ w : W, w • x := by
  have hs (x : B) : ∃ a, algebraMap A B a = ∑ w : W, w • x := by
    apply Algebra.IsInvariant.isInvariant (G := W)
    intro g
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun w => (mul_smul g w x).symm)
  choose T ht using hs
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_ }, ht⟩
  · intro x y
    apply inj
    simp [ht, smul_add, Finset.sum_add_distrib]
  · intro a x
    apply inj
    change algebraMap A B (T (a • x)) = algebraMap A B (a * T x)
    rw [ht, map_mul, ht, ← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => smul_comm w a x

variable {A}
variable {T : B →ₗ[A] A} (hT : ∀ x, algebraMap A B (T x) = ∑ w : W, w • x)

include hT in
omit [SMulCommClass W A B] in
theorem trace_expansion [DecidableEq W] {n : ℕ} {a b : Fin n → B}
    (hd : ∀ w : W, ∑ i, a i * (w • b i) = if w = 1 then 1 else 0)
    (x : B) : ∑ i, T (b i * x) • a i = x := by
  calc
    _ = ∑ i, ∑ w : W, (a i * (w • b i)) * (w • x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, hT, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [MulSemiringAction.smul_mul, mul_comm _ (a i), mul_assoc]
    _ = x := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hd]
      simp

theorem finite_projective {n : ℕ} {a b : Fin n → B}
    (expansion : ∀ x, ∑ i, T (b i * x) • a i = x) :
    Module.Finite A B ∧ Module.Projective A B := by
  let u : B →ₗ[A] (Fin n → A) := LinearMap.pi fun i => T.comp (LinearMap.mulLeft A (b i))
  let v := Fintype.linearCombination A a
  have h (x : B) : v (u x) = x := expansion x
  exact ⟨Module.Finite.of_surjective v (fun x => ⟨u x, h x⟩),
    Module.Projective.of_split u v (LinearMap.ext h)⟩

include hT in
theorem tensor_expansion {n : ℕ} {a b : Fin n → B}
    (expansion : ∀ x, ∑ i, T (b i * x) • a i = x) (z : B ⊗[A] B) :
    z = ∑ i, (∑ w : W, (w • b i) * graph A w z) ⊗ₜ[A] a i := by
  induction z with
  | tmul x y =>
    conv_lhs => rhs; rw [← expansion y]
    rw [TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, hT, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    rw [graph_tmul, MulSemiringAction.smul_mul, mul_assoc, mul_comm _ x]
  | add x y hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, TensorProduct.add_tmul]
    exact congrArg₂ (· + ·) hx hy

end

/-- The diagonal ideal is idempotent, since its elements are killed by
the characteristic function of the identity graph. -/
theorem unramified (e : B ⊗[A] B)
    (hone : graph A (1 : W) e = 1)
    (hzero : ∀ w : W, w ≠ 1 → graph A w e = 0)
    (separate : ∀ z : B ⊗[A] B, (∀ w : W, graph A w z = 0) → z = 0) :
    Algebra.FormallyUnramified A B := by
  let I := KaehlerDifferential.ideal A B
  have hmem (x : B ⊗[A] B) : x ∈ I ↔ graph A (1 : W) x = 0 := by
    rw [graph_one]
    exact RingHom.mem_ker
  have h : 1 - e ∈ I := (hmem _).mpr (by rw [map_sub, map_one, hone, sub_self])
  refine ⟨(Ideal.cotangent_subsingleton_iff I).mpr
    (le_antisymm Ideal.mul_le_left ?_)⟩
  intro x hx
  have hz : e * x = 0 := by
    apply separate
    intro w
    rw [map_mul]
    by_cases hw : w = 1
    · rw [hw, (hmem x).mp hx, mul_zero]
    · rw [hzero w hw, zero_mul]
  simpa only [sub_mul, one_mul, hz, sub_zero] using Ideal.mul_mem_mul h hx

/-- A free action of a finite group realizes a finite étale extension
over its invariants. The base ring need not be Noetherian. -/
theorem finite_etale [Finite W] [Algebra.IsInvariant A B W]
    (inj : Function.Injective (algebraMap A B))
    (free : ∀ w : W, w ≠ 1 → Ideal.span (Set.range fun x : B => w • x - x) = ⊤) :
    Module.Finite A B ∧ Algebra.Etale A B := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨e, he⟩ := graph_surjective A free (fun w => if w = 1 then 1 else 0)
  obtain ⟨n, a, b, he'⟩ := TensorProduct.exists_sum_tmul_eq e
  have hd (w : W) : ∑ i, a i * (w • b i) = if w = 1 then 1 else 0 := by
    simpa only [he', map_sum, graph_tmul] using he w
  obtain ⟨T, hT⟩ := exists_trace A (W := W) inj
  have expansion := trace_expansion hT hd
  obtain ⟨hfin, hproj⟩ := finite_projective expansion
  have : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  have : Algebra.FormallyUnramified A B := by
    refine unramified A e (W := W) (by simp [he]) (fun w hw => by simp [he, hw]) ?_
    intro z hz
    simpa [hz] using tensor_expansion hT expansion z
  exact ⟨hfin, Algebra.Etale.of_formallyUnramified_of_flat⟩

end Liu1912.Cartan.FreeAction
