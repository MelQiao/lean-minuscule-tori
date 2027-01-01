module

public import CurvePairFinite
public import CurveHomogeneous

/-! It suffices to specify frame changes on homogeneous Weyl
invariants. The Reynolds sum preserves degree, and its restriction
to invariants is multiplication by a unit. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

abbrev Degree (n : ℕ) (b : Functions M) := b ∈ (SymmetricAlgebra.ι ℂ M).range ^ n

theorem homogeneous_induction (a : Functions M) :
    ∀ p : Functions M → Prop, (∀ {x y}, p x → p y → p (x + y)) →
    (∀ n x, Degree n x → p x) → p a := by
  induction a using SymmetricAlgebra.induction with
  | algebraMap r =>
    intro p _ h
    exact h 0 _ (by rw [Degree, pow_zero]; exact Submodule.mem_one.mpr ⟨_, rfl⟩)
  | ι x =>
    intro p _ h
    exact h 1 _ (by rw [Degree, pow_one]; exact ⟨_, rfl⟩)
  | add _ _ ih jh =>
    intro p add h
    exact add (ih p add h) (jh p add h)
  | mul a b ih jh =>
    intro p add h
    refine ih (fun x => p (x * b)) (by
      intro x y hx hy
      rw [add_mul]
      exact add hx hy) ?_
    intro i x hx
    refine jh (fun y => p (x * y)) (by
      intro y z hy hz
      rw [mul_add]
      exact add hy hz) ?_
    intro j y hy
    exact h (i + j) _ (by rw [Degree, pow_add]; exact Submodule.mul_mem_mul hx hy)

theorem transport_degree (g : P.Aut) {n : ℕ} {b : Functions M} (hb : Degree n b) :
    Degree n (transport g b) := by
  unfold Degree at *
  induction hb using Submodule.pow_induction_on_left' with
  | algebraMap z =>
    rw [AlgHom.commutes, pow_zero]
    exact Submodule.mem_one.mpr ⟨_, rfl⟩
  | add _ _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | mem_mul _ hm i x _ ih =>
    obtain ⟨y, rfl⟩ := hm
    rw [map_mul, transport_linear, pow_succ']
    exact Submodule.mul_mem_mul ⟨_, rfl⟩ ih

theorem invariant_ext [Finite P.weylGroup] {A : Type} [CommRing A] (f g : weylRing P →+* A)
    (he : ∀ n (b : weylRing P), Degree n b.val → f b = g b) : f = g := by
  let _ := Fintype.ofFinite P.weylGroup
  let _ := action P.weylGroup.subtype
  have := action_comm P.weylGroup.subtype
  have : SMulCommClass P.weylGroup (weylRing P) (Functions M) := by
    refine ⟨fun w a b => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * (w • b)) (a.property w)
  have : Algebra.IsInvariant (weylRing P) (Functions M) P.weylGroup :=
    inferInstanceAs (Algebra.IsInvariant (FixedPoints.subalgebra ℂ (Functions M) P.weylGroup)
      (Functions M) P.weylGroup)
  obtain ⟨T, ht⟩ := FreeAction.exists_trace (weylRing P) (B := Functions M) (W := P.weylGroup)
    (fun _ _ h => Subtype.ext h)
  have agree (a : Functions M) : f (T a) = g (T a) := by
    refine homogeneous_induction a (fun x => f (T x) = g (T x)) ?_ ?_
    · intro x y hx hy
      rw [map_add, map_add, map_add, hx, hy]
    · intro i b hb
      refine he i _ ?_
      change Degree i (algebraMap (weylRing P) (Functions M) (T b))
      rw [ht]
      exact Submodule.sum_mem _ fun w _ => transport_degree w.val hb
  apply RingHom.ext
  intro b
  have e : T b.val = Fintype.card P.weylGroup * b := by
    apply Subtype.ext
    change algebraMap (weylRing P) (Functions M) (T b.val) =
      algebraMap (weylRing P) (Functions M) (Fintype.card P.weylGroup * b)
    rw [ht, map_mul, map_natCast]
    simp only [show ∀ w : P.weylGroup, w • b.val = b.val from b.property, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rfl
  have unit : IsUnit (Fintype.card P.weylGroup : ℂ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast Fintype.card_ne_zero)
  have u := unit.map (f.comp (algebraMap ℂ (weylRing P)))
  rw [map_natCast] at u
  have h := agree b.val
  rw [e, map_mul, map_mul, map_natCast, map_natCast] at h
  exact u.mul_left_cancel h

end Liu1912.Cartan.Based.PairGlue
