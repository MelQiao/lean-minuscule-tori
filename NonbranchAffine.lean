module

public import Nonbranch
public import FibreQuotient
public import ProductPlace

/-! Liu v3, p. 384. In the unramified case the affine projections themselves
extend to the base Laurent field. Their centres select the factors of the
completed fibre before we evaluate a Weil restriction point. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine.UnramifiedSource
open scoped Pointwise
open LocalFactors Quadratic TensorProduct FreeAbelianGroup

theorem positive {M : Type} [Field M] [Algebra L M] (v : Order M)
    (hv : Nonbranch.IntegralOrder v) (i : M →ₐ[L] L) (x : M) :
    Vanishes upstairs (i x) ↔ Vanishes v x := by
  constructor
  · rintro (h | ⟨a, ha, hp⟩)
    · exact Or.inl (i.injective (h.trans (map_zero i).symm))
    obtain ⟨w, rfl⟩ := (Nonbranch.pull i).surjective a
    change 0 < ord (Nonbranch.pull i w) at hp
    rw [Nonbranch.pull_order i v hv] at hp
    exact Or.inr ⟨w, i.injective ha, hp⟩
  · rintro (rfl | ⟨w, hw, hp⟩)
    · exact Or.inl (map_zero i)
    refine Or.inr ⟨Nonbranch.pull i w, congrArg i hw, ?_⟩
    change 0 < ord (Nonbranch.pull i w)
    rwa [Nonbranch.pull_order i v hv]

variable (G : Type) [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] {n : ℕ} [MulAction G (Fin n)]
  (p : Ideal A) [Finite G] [IsGaloisGroup G A B]
  (c : p.primesOver B) (h : ∀ g : G, g • c = c → g = 1)

local notation "D" => (invariant G A B (Fin n))
local notation "Y" => p.primesOver D

def labels (h : ∀ g : G, g • c = c → g = 1) : Fin n ≃ Y :=
  (unramifiedEquiv G c h).symm.trans (pointEquiv G p)

theorem labels_apply (j : Fin n) : labels G p c h j = image G p (c, j) := rfl

variable [Algebra A L]
  {F : p.primesOver (invariant G A B (Fin n)) → Type} [∀ y, Field (F y)] [∀ y, Algebra L (F y)]
  (e : L ⊗[A] (invariant G A B (Fin n)) ≃ₐ[L] (∀ y, F y)) (κ : B →ₐ[A] L)
  (v : ∀ y, Order (F y))

def puncture (j : Fin n) : (∀ y, F y) →ₐ[L] L :=
  (Algebra.TensorProduct.lift (Algebra.ofId L L) (κ.comp (projection G j))
    (fun _ _ => Commute.all _ _)).comp e.symm.toAlgHom

omit [Finite G] [IsGaloisGroup G A B] in
theorem puncture_pure (j : Fin n) (t : L) (f : D) :
    puncture G p e κ j (e (t ⊗ₜ[A] f)) = t * κ (projection G j f) := by
  rw [puncture, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.lift_tmul]
  rfl

variable (hv : ∀ y, Nonbranch.IntegralOrder (v y))
  (centre : ∀ (f : (invariant G A B (Fin n))) y,
    Vanishes (v y) (e (1 ⊗ₜ[A] f) y) ↔ f ∈ y.val)
  (above : ∀ a, Vanishes upstairs (κ a) ↔ a ∈ c.val)

include hv centre above in
theorem factor_label (j : Fin n) :
    ∃ i : F (labels G p c h j) →ₐ[L] L,
      i.comp (Pi.evalAlgHom L F (labels G p c h j)) = puncture G p e κ j := by
  let _ : Finite Y := Finite.of_surjective _ (labels G p c h).surjective
  obtain ⟨y, i, hi⟩ := factorField (puncture G p e κ j)
  have eq : y = labels G p c h j := by
    rw [labels_apply]
    apply Subtype.ext
    ext f
    change f ∈ y.val ↔ projection G j f ∈ c.val
    rw [← centre, ← above, ← positive _ (hv y) i]
    change Vanishes upstairs (i.comp (Pi.evalAlgHom L F y) (e (1 ⊗ₜ[A] f))) ↔ _
    rw [hi, puncture_pure, one_mul]
  rw [← eq]
  exact ⟨i, hi⟩

include hv centre above in
/-- All local field embeddings are obtained from the affine projections.
No choice of scalar normalization on the projected functions is required. -/
theorem from_quotient :
    ∃ inc : ∀ y, F y →ₐ[L] L, ∀ j, Nonbranch.sheet (labels G p c h) inc j = puncture G p e κ j := by
  have ex (y : Y) : ∃ i : F y →ₐ[L] L,
      i.comp (Pi.evalAlgHom L F y) = puncture G p e κ ((labels G p c h).symm y) := by
    obtain ⟨j, rfl⟩ := (labels G p c h).surjective y
    rw [Equiv.symm_apply_apply]
    exact factor_label G p c h e κ v hv centre above j
  choose inc hi using ex
  exact ⟨inc, fun j => by simpa only [Nonbranch.sheet, Equiv.symm_apply_apply] using hi (labels G p c h j)⟩

include hv centre above in
theorem sheet_affine :
    ∃ inc : ∀ y, F y →ₐ[L] L, ∀ (j : Fin n) (f : D),
      Nonbranch.sheet (labels G p c h) inc j (e (1 ⊗ₜ[A] f)) = κ (projection G j f) := by
  obtain ⟨inc, hi⟩ := from_quotient G p c h e κ v hv centre above
  exact ⟨inc, fun j f => by rw [hi, puncture_pure, one_mul]⟩

def project (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n) : U :=
  Additive.ofMul (Units.map (Nonbranch.projection (puncture G p e κ j)).toRingHom.toMonoidHom a)

omit [Finite G] [IsGaloisGroup G A B] in
theorem project_affine (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n) (f : D)
    (ha : (Nonbranch.points a).val = e (1 ⊗ₜ[A] f)) :
    (project G p e κ a j).toMul.val = κ (projection G j f) := by
  change Nonbranch.projection (puncture G p e κ j) a.val = _
  rw [Nonbranch.evaluation, ha, puncture_pure, one_mul]

include h hv centre above in
theorem project_bijective : Function.Bijective (project G p e κ) := by
  obtain ⟨inc, hi⟩ := from_quotient G p c h e κ v hv centre above
  have eq : Nonbranch.project (labels G p c h) inc = project G p e κ := by
    funext a j
    rw [Nonbranch.project, hi]
    rfl
  rw [← eq]
  exact Nonbranch.project_bijective _ _

include hv centre above in
theorem project_order (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n) :
    ord (project G p e κ a j) = toFinsupp (Nonbranch.div (labels G p c h) v a) j := by
  obtain ⟨inc, hi⟩ := from_quotient G p c h e κ v hv centre above
  have eq : project G p e κ a j = Nonbranch.project (labels G p c h) inc a j := by
    rw [Nonbranch.project, hi]
    rfl
  rw [eq, Nonbranch.project_order _ _ _ hv]

include hv centre above in
open scoped Classical in
/-- Express the projected order as a coefficient on actual primes of the
quotient, via the same contraction map used for the geometric divisor. -/
theorem project_order_prime (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n) :
    ord (project G p e κ a j) = toFinsupp
      (divisor G p c (Nonbranch.div (labels G p c h) v a)) (image G p (c, j)) := by
  rw [project_order G p c h e κ v hv centre above, divisor_coeff]
  simp only [← labels_apply G p c h, Equiv.apply_eq_iff_eq]
  simp

end Liu1912.Fibre.Affine.UnramifiedSource
