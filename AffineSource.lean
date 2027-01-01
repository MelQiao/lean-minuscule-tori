module

public import InertiaLift
public import CanonicalSource
public import ProductPlace

/-! From the affine quotient to the ramified source of Liu v3, Step 2.
The completion comparison is used as a product decomposition with
the specified centres. No sheet embedding, multiplicity, or chart is supplied. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open scoped Pointwise
open LocalFactors Quadratic TensorProduct

variable (G : Type) [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B]
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  (p : Ideal A) [Finite G] [IsGaloisGroup G A B]
  (c : p.primesOver B) (b : Branch T) (s : G)
  (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hs : ∀ i, s • i = b.s i)

local notation "D" => (invariant G A B (Fin n))
local notation "Y" => p.primesOver D

def labels (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hs : ∀ i, s • i = b.s i) :
    b.Point ≃ Y :=
  (branchEquiv G c b s h hs).symm.trans (pointEquiv G p)

theorem labels_proj (j : Fin n) :
    labels G p c b s h hs (b.proj j) = image G p (c, j) := by
  rw [← branch_label G c b s h hs j, labels, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

variable [Algebra A K] [Algebra A L] [IsScalarTower A K L]
  {F : p.primesOver (invariant G A B (Fin n)) → Type} [∀ y, Field (F y)] [∀ y, Algebra K (F y)]
  (e : K ⊗[A] (invariant G A B (Fin n)) ≃ₐ[K] (∀ y, F y)) (κ : B →ₐ[A] L)
  (v : ∀ y, Order (F y))

def puncture (j : Fin n) : (∀ y, F y) →ₐ[K] L :=
  (Algebra.TensorProduct.lift (Algebra.ofId K L) (κ.comp (projection G j))
    (fun _ _ => Commute.all _ _)).comp e.symm.toAlgHom

omit [NeZero n] [Finite G] [IsGaloisGroup G A B] in
theorem puncture_pure (j : Fin n) (t : K) (f : D) :
    puncture G p e κ j (e (t ⊗ₜ[A] f)) = t.val * κ (projection G j f) := by
  rw [puncture, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.lift_tmul]
  rfl

omit [Finite G] [IsGaloisGroup G A B] in
include hs in
theorem puncture_action (act : ∀ a, κ (s • a) = twist (κ a)) (j : Fin n) (a : ∀ y, F y) :
    puncture G p e κ (b.s j) a = twist (puncture G p e κ j a) := by
  change _ = involution _
  obtain ⟨z, rfl⟩ := e.surjective a
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | tmul t f =>
    rw [puncture_pure, puncture_pure, ← hs, projection_smul, act, map_mul]
    change _ = twist t.val * twist _
    rw [fixed_base]


/- The two centre tests refer only to the affine functions regular
on the given neighbourhood. -/
variable (hv : ∀ y, IntegralOrder (v y))
  (centre : ∀ (f : (invariant G A B (Fin n))) y,
    Vanishes (v y) (e (1 ⊗ₜ[A] f) y) ↔ f ∈ y.val)
  (above : ∀ a, Vanishes upstairs (κ a) ↔ a ∈ c.val)

include hv centre above in
theorem factor_label (j : Fin n) :
    ∃ i : F (labels G p c b s h hs (b.proj j)) →ₐ[K] L,
      evalAt _ i = puncture G p e κ j := by
  let _ : Finite Y := Finite.of_surjective _ (labels G p c b s h hs).surjective
  obtain ⟨y, i, hi⟩ := factorField (puncture G p e κ j)
  change evalAt y i = puncture G p e κ j at hi
  have eq : y = labels G p c b s h hs (b.proj j) := by
    rw [labels_proj]
    apply Subtype.ext
    ext f
    change f ∈ y.val ↔ projection G j f ∈ c.val
    rw [← centre, ← above, ← positive _ (hv y) i]
    change Vanishes upstairs (evalAt y i (e (1 ⊗ₜ[A] f))) ↔ _
    rw [hi, puncture_pure]
    simp
  rw [← eq]
  exact ⟨i, hi⟩

variable [IsDomain B] (inj : Function.Injective κ)

omit [NeZero n] in
include inj in
theorem puncture_injective : Function.Injective (puncture G p e κ) := by
  intro i j he
  let _ : FaithfulSMul G B := IsGaloisGroup.faithful A
  apply projection_injective G (A := A) (B := B)
  apply AlgHom.ext
  intro f
  apply inj
  have hh := DFunLike.congr_fun he (e (1 ⊗ₜ[A] f))
  rw [puncture_pure, puncture_pure] at hh
  simpa using hh

/-- A fixed embedding into L forces every other K-embedding of the same
factor to coincide with it. -/
theorem unique_fixed {M : Type} [Field M] [Algebra K M] (i i' : M →ₐ[K] L)
    (h : ∀ a, twist (i a) = i a) : i = i' := by
  apply AlgHom.ext
  intro a
  let t : K := ⟨i a, (fixed_iff _).mp (h a)⟩
  have he : algebraMap K M t = a := i.injective (i.commutes t)
  have eq := (i.commutes t).trans (i'.commutes t).symm
  rwa [he] at eq

theorem reflection_moves : ∃ j, b.s j ≠ j := by
  obtain ⟨H, w, hw⟩ := b
  change ∃ j, w j ≠ j
  induction hw with
  | simple i =>
    refine ⟨T.base i, fun e => T.nonzero ?_⟩
    have m := T.basis i i
    simpa [e, axis] using m.symm
  | @conj i w _ ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨T.s i j, fun e => hj ?_⟩
    simp only [Function.comp_apply, H.invol] at e
    exact (Function.Involutive.injective (H.invol i)) e

include h hs hv centre above inj in
/-- Recover compatibility on all upstairs affine functions. A trivial lift
would identify the two distinct generic projections in a moved pair. -/
theorem inertia_action (a : B) : κ (s • a) = twist (κ a) := by
  obtain ⟨g, hg, he⟩ := inertia_lift G κ inj p c above
  rcases (h g).mp hg with hg1 | hgs
  · subst g
    obtain ⟨j, hj⟩ := reflection_moves b
    exfalso
    apply hj
    apply puncture_injective G p e κ inj
    have fix (z : ∀ y, F y) : puncture G p e κ j z = twist (puncture G p e κ j z) := by
      obtain ⟨x, rfl⟩ := e.surjective z
      change _ = involution _
      induction x using TensorProduct.inductionOn with
      | add x y ih jh => rw [map_add, map_add, map_add, ← ih, ← jh]
      | tmul t f =>
        rw [puncture_pure, map_mul]
        change _ = twist t.val * twist _
        rw [fixed_base, ← he, one_smul]
    obtain ⟨i, hi⟩ := factor_label G p c b s h hs e κ v hv centre above j
    have hl : b.proj (b.s j) = b.proj j := (b.proj_eq _ _).mpr (.inr rfl)
    have other := factor_label G p c b s h hs e κ v hv centre above (b.s j)
    rw [hl] at other
    obtain ⟨i', hi'⟩ := other
    have eq : i = i' := by
      apply unique_fixed
      intro x
      obtain ⟨z, hz⟩ := Function.surjective_eval (labels G p c b s h hs (b.proj j)) (β := F) x
      have H := (fix z).symm
      rw [← hi] at H
      exact hz ▸ H
    rw [← hi', ← hi, eq]
  · subst g
    exact he a

include hv centre above inj in
theorem from_quotient :
    ∃ C : Cover b F, C.label = labels G p c b s h hs ∧ C.v = v ∧
      ∀ j, C.projection j = puncture G p e κ j := by
  choose i hi using factor_label G p c b s h hs e κ v hv centre above
  refine ⟨⟨labels G p c b s h hs, i, v, fun j => regular_of_integral _ _ (hv _), ?_, ?_⟩,
    rfl, rfl, hi⟩
  · intro j a
    rw [hi, hi]
    exact puncture_action G p b s hs e κ
      (inertia_action G p c b s h hs e κ v hv centre above inj) j a
  · intro j j' hj
    apply puncture_injective G p e κ inj
    exact (hi j).symm.trans (hj.trans (hi j'))


/- Phase 1 endpoint. Every coordinate is fixed on the coordinate ring by
the original projection, and each multiplicity is derived from the order
at the prime obtained by contraction along that projection. -/
include hv centre above inj in
theorem ramified_source {R : Type} [CommRing R] [Algebra K R]
    (W : Weil R (∀ y, F y)) :
    ∃ S : Source b R,
      (∀ j, S.split (mon _ (FreeAbelianGroup.of j)) =
        (W.coordinate (puncture G p e κ j)).val) ∧
      (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
        (if b.s j = j then 2 else 1) *
        (v (image G p (c, j))).val (LocalFactors.component (W.points q) (image G p (c, j)))) ∧
      (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
        b.pullOrder (divisorOn v (labels G p c b s h hs) (W.points q)) j) ∧
      Function.Surjective (fun q => divisorOn v (labels G p c b s h hs) (W.points q)) := by
  obtain ⟨C, hl, ho, hp⟩ := from_quotient G p c b s h hs e κ v hv centre above inj
  refine ⟨C.source W, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [← hp]
    exact C.normalized W j
  · intro q j
    rw [C.source_order W, Branch.pullOrder, Cover.div, hl, ho, coeff, labels_proj]
  · intro q j
    rw [C.source_order W, Cover.div, hl, ho]
  · exact (divisor_onto v (labels G p c b s h hs)).comp W.points.surjective

end Liu1912.Fibre.Affine
