module

public import Ramification
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Order.Setoid.Basic

/-! Construction 19.3(2) and Proposition 19.13, Step 2 (v3, pp. 371–372, 384).
Work on the support of one fibre. Divisors count each point once, independently
of the multiplicity in the scheme-theoretic fibre. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre
open FreeAbelianGroup MulAction

variable (G : Type) [Group G] {C I : Type} [MulAction G C] [MulAction G I]

abbrev Point (C I : Type) [MulAction G C] [MulAction G I] :=
  orbitRel.Quotient G (C × I)

def label (c : C) (i : I) : Point G C I := Quotient.mk (orbitRel G _) (c, i)

/-- The equality of classes preceding (19.11). -/
theorem label_smul (g : G) (c : C) (i : I) :
    label G (g • c) (g • i) = label G c i :=
  Quotient.sound (s := orbitRel G _) ⟨g, rfl⟩

theorem label_eq (c : C) (i j : I) :
    label G c i = label G c j ↔ ∃ g : G, g • c = c ∧ g • j = i := by
  simp only [label, Quotient.eq, orbitRel_apply, mem_orbit_iff, Prod.smul_mk, Prod.mk.injEq]

def push (c : C) : Words I →+ Words (Point G C I) := map (label G c)

theorem degree_push (c : C) (m : Words I) : degree (push G c m) = degree m :=
  on_letters (degree.comp (push G c)) degree (by intro i; simp [push]) m

/-- Formula (19.11), with the same left action on both factors. -/
theorem transport (g : G) (c : C) (m : Words I) :
    push G (g • c) (map (g • ·) m) = push G c m := by
  rw [push, ← map_comp_apply, show label G (g • c) ∘ (g • ·) = (label G c : I → _) from
    funext (label_smul G g c)]
  rfl

omit [MulAction G I] in
open scoped Classical in
/-- Coefficients on a finite set of labels are added over the preimage. -/
theorem map_coeff {P : Type} [DecidableEq P] [Fintype I] (f : I → P) (m : Words I) (p : P) :
    toFinsupp (map f m) p = ∑ i, (if f i = p then toFinsupp m i else 0) := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of i =>
    simp only [map_of_apply, toFinsupp_of, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  | neg m ih =>
    simp only [map_neg, Finsupp.neg_apply, ih, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  | add m n ih jh =>
    simp only [map_add, Finsupp.add_apply, ih, jh, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp

open scoped Classical in
theorem push_coeff [Fintype I] (c : C) (m : Words I) (p : Point G C I) :
    toFinsupp (push G c m) p = ∑ i, (if label G c i = p then toFinsupp m i else 0) :=
  map_coeff (label G c) m p

variable [IsPretransitive G C]

theorem label_surjective (c : C) : Function.Surjective (label G c : I → _) := by
  intro p
  induction p using Quotient.inductionOn with
  | _ x =>
    obtain ⟨d, j⟩ := x
    obtain ⟨g, rfl⟩ := exists_smul_eq G d c
    exact ⟨g • j, label_smul G g d j⟩

theorem push_surjective (c : C) : Function.Surjective (push G c : Words I →+ _) := by
  obtain ⟨f, hf⟩ := (label_surjective G (I := I) c).hasRightInverse
  intro d
  refine ⟨map f d, ?_⟩
  rw [push, ← map_comp_apply, show label G c ∘ f = id from funext hf, map_id_apply]

def orbitEquiv (c : C) :
    orbitRel.Quotient (stabilizer G c) I ≃ Point G C I := by
  refine (Quotient.congrRight ?_).trans
    (Setoid.quotientKerEquivOfSurjective _ (label_surjective G c))
  intro i j
  change _ ↔ label G c i = label G c j
  rw [label_eq]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.val, g.property, hg⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨g, hg⟩, h⟩

theorem orbitEquiv_mk (c : C) (i : I) :
    orbitEquiv G c (Quotient.mk (orbitRel (stabilizer G c) I) i) = label G c i := rfl

section
variable (c : C) (h : ∀ g : G, g • c = c → g = 1)

def unramifiedEquiv (h : ∀ g : G, g • c = c → g = 1) : Point G C I ≃ I :=
  (Equiv.ofBijective (label G c) ⟨by
    intro i j hij
    obtain ⟨g, hg, rfl⟩ := (label_eq G c i j).mp hij
    rw [h g hg, one_smul], label_surjective G c⟩).symm

theorem unramified_label (i : I) :
    unramifiedEquiv G c h (label G c i) = i :=
  (unramifiedEquiv G c h).apply_symm_apply i

theorem unramified_push (m : Words I) :
    equivOfEquiv (unramifiedEquiv G c h) (push G c m) = m := by
  change map _ (map _ m) = m
  rw [← map_comp_apply, show unramifiedEquiv G c h ∘ label G c = (id : I → I) from
    funext (unramified_label G c h), map_id_apply]

end

section
variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} [MulAction G (Fin n)]
variable (c : C) (b : Branch B) (s : G) (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s)
  (hs : ∀ i, s • i = b.s i)

omit [IsPretransitive G C] in
include h hs in
theorem branch_label_eq (i j : Fin n) :
    label G c i = label G c j ↔ i = j ∨ i = b.s j := by
  rw [label_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases (h g).mp hg with rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (hs _)
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul G c, one_smul G _⟩
    · exact ⟨s, (h s).mpr (Or.inr rfl), hs _⟩

def branchEquiv (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hs : ∀ i, s • i = b.s i) :
    Point G C (Fin n) ≃ b.Point :=
  ((Quotient.congrRight (r := b.orbit) (r' := Setoid.ker (label G c))
    fun i j => (branch_label_eq G c b s h hs i j).symm).trans
      (Setoid.quotientKerEquivOfSurjective _ (label_surjective G c))).symm

theorem branch_label (i : Fin n) :
    branchEquiv G c b s h hs (label G c i) = b.proj i :=
  (branchEquiv G c b s h hs).apply_symm_apply (b.proj i)

theorem branch_push (m : Words (Fin n)) :
    equivOfEquiv (branchEquiv G c b s h hs) (push G c m) = b.push m := by
  change map _ (map _ m) = _
  rw [← map_comp_apply, show branchEquiv G c b s h hs ∘ label G c = b.proj from
    funext (branch_label G c b s h hs)]
  rfl

end

namespace Affine

open scoped Pointwise

variable (A B I : Type) [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [MulAction G I]

/-- On the disjoint union of copies of Spec B, the action moves both the
point and its label. The inverse acts on the argument of a function. -/
@[instance_reducible] def diagonal : MulSemiringAction G (I → B) where
  smul g f i := g • f (g⁻¹ • i)
  one_smul f := by
    funext i
    change (1 : G) • f ((1 : G)⁻¹ • i) = f i
    simp
  mul_smul g h f := by
    funext i
    change (g * h) • f ((g * h)⁻¹ • i) = g • h • f (h⁻¹ • g⁻¹ • i)
    simp [mul_smul]
  smul_zero g := funext fun _ => smul_zero g
  smul_add g f k := funext fun _ => smul_add g _ _
  smul_one g := funext fun _ => smul_one g
  smul_mul g f k := funext fun _ => smul_mul' g _ _

attribute [local instance 2000] diagonal

local instance (priority := 2000) diagonal_smul : SMul G (I → B) :=
  (diagonal G B I).toSMul

local instance diagonal_comm : SMulCommClass G A (I → B) where
  smul_comm g a f := funext fun i => smul_comm g a (f (g⁻¹ • i))

/-- The coordinate ring of the affine quotient. -/
abbrev invariant : Subalgebra A (I → B) := FixedPoints.subalgebra A (I → B) G

variable {A B I}

def projection (i : I) : invariant G A B I →ₐ[A] B :=
  (Pi.evalAlgHom A (fun _ : I => B) i).comp (invariant G A B I).val

theorem projection_smul (g : G) (i : I) (f : invariant G A B I) :
    projection G (g • i) f = g • projection G i f := by
  have h : g • f.val (g⁻¹ • g • i) = f.val (g • i) := congrFun (f.property g) (g • i)
  rw [inv_smul_smul] at h
  exact h.symm

variable (p : Ideal A)

/-- The prime in the product algebra determined by one component. -/
def component (z : p.primesOver B × I) : Ideal (I → B) :=
  z.1.val.comap (Pi.evalRingHom (fun _ : I => B) z.2)

theorem component_injective : Function.Injective (component (B := B) (I := I) p) := by
  rintro ⟨c, i⟩ ⟨d, j⟩ h
  have e : (⟨i, ⟨c.val, c.property.1⟩⟩ : Σ _ : I, PrimeSpectrum B) =
      ⟨j, ⟨d.val, d.property.1⟩⟩ :=
    PrimeSpectrum.sigmaToPi_injective (fun _ : I => B) (PrimeSpectrum.ext h)
  obtain rfl : i = j := congrArg Sigma.fst e
  exact Prod.ext (Subtype.ext (congrArg (fun z => z.snd.asIdeal) e)) rfl

theorem component_smul (g : G) (z : p.primesOver B × I) :
    component p (g • z) = g • component p z := by
  ext f
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  change f (g • z.2) ∈ g • z.1.val ↔ g⁻¹ • f ((g⁻¹)⁻¹ • z.2) ∈ z.1.val
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]

/-- The prime of the quotient is obtained by pulling functions back along the
actual projection at a label. -/
def image (z : p.primesOver B × I) : p.primesOver (invariant G A B I) :=
  ⟨z.1.val.comap (projection G z.2), Ideal.comap_isPrime _ _, ⟨Ideal.over_def z.1.val p⟩⟩

theorem image_under (z : p.primesOver B × I) :
    (image G p z).val = (component p z).under (invariant G A B I) := rfl

/-- Divisors obtained directly from contraction along the projections. -/
def divisor (c : p.primesOver B) : Words I →+ Words (p.primesOver (invariant G A B I)) :=
  map fun i => image G p (c, i)

theorem degree_divisor (c : p.primesOver B) (m : Words I) :
    degree (divisor G p c m) = degree m :=
  on_letters (degree.comp (divisor G p c)) degree (by intro i; simp [divisor]) m

open scoped Classical in
theorem divisor_coeff [Fintype I] (c : p.primesOver B) (m : Words I)
    (q : p.primesOver (invariant G A B I)) :
    toFinsupp (divisor G p c m) q =
      ∑ i, (if image G p (c, i) = q then toFinsupp m i else 0) :=
  map_coeff (fun i => image G p (c, i)) m q

variable [Finite G]

theorem image_eq (x y : p.primesOver B × I) :
    image G p x = image G p y ↔ orbitRel G _ x y := by
  rw [Subtype.ext_iff, image_under, image_under]
  let : (component p x).IsPrime := Ideal.comap_isPrime _ _
  let : (component p y).IsPrime := Ideal.comap_isPrime _ _
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq _ _ G
      (component p y) (component p x) h.symm
    exact ⟨g, component_injective p ((component_smul G p g y).trans hg.symm)⟩
  · rintro ⟨g, rfl⟩
    rw [component_smul]
    exact Ideal.under_smul _ _ _

variable [Finite I]

theorem image_surjective :
    Function.Surjective (image G p (B := B) (I := I)) := by
  intro q
  let : Algebra.IsIntegral (invariant G A B I) (I → B) :=
    Algebra.IsInvariant.isIntegral _ _ G
  obtain ⟨P⟩ : Nonempty (q.val.primesOver (I → B)) := Ideal.nonempty_primesOver q.val
  obtain ⟨i, c, hc⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    (R := fun _ : I => B) ⟨P.val, P.property.1⟩
  have e : c.asIdeal.comap (Pi.evalRingHom (fun _ : I => B) i) = P.val :=
    congrArg PrimeSpectrum.asIdeal hc
  have hp := (Ideal.LiesOver.trans P.val q.val p).over
  rw [← e] at hp
  refine ⟨(⟨c.asIdeal, c.isPrime, ⟨hp⟩⟩, i), Subtype.ext ?_⟩
  rw [image_under, Ideal.over_def P.val q.val]
  exact congrArg (Ideal.under (invariant G A B I)) e

/-- The support of the affine quotient fibre, via contraction of primes.
No transitivity assumption on the labels or the upper fibre is needed. -/
def pointEquiv : Point G (p.primesOver B) I ≃ p.primesOver (invariant G A B I) :=
  (Quotient.congrRight (fun x y => (image_eq G p x y).symm)).trans
    (Setoid.quotientKerEquivOfSurjective _ (image_surjective G p))

theorem pointEquiv_label (c : p.primesOver B) (i : I) :
    pointEquiv G p (label G c i) = image G p (c, i) := rfl

theorem divisor_eq (c : p.primesOver B) (m : Words I) :
    divisor G p c m = equivOfEquiv (pointEquiv G p) (push G c m) :=
  map_comp_apply (f := label G c) (g := pointEquiv G p) m

theorem divisor_transport (g : G) (c : p.primesOver B) (m : Words I) :
    divisor G p (g • c) (map (g • ·) m) = divisor G p c m := by
  rw [divisor_eq, transport, ← divisor_eq]

omit [Finite G] in
/-- Over a closed point of a module-finite cover all these primes are closed. -/
theorem isMaximal [Module.Finite A B] [p.IsMaximal] (q : p.primesOver (invariant G A B I)) :
    q.val.IsMaximal :=
  Ideal.IsMaximal.of_liesOver_isMaximal _ p

variable [IsGaloisGroup G A B]

/-- On an affine Galois cover, transitivity of the primes above p follows
from the invariant ring property. -/
def fibreEquiv (c : p.primesOver B) :
    orbitRel.Quotient (stabilizer G c) I ≃ p.primesOver (invariant G A B I) :=
  (orbitEquiv G c).trans (pointEquiv G p)

theorem fibreEquiv_mk (c : p.primesOver B) (i : I) :
    fibreEquiv G p c (Quotient.mk (orbitRel (stabilizer G c) I) i) = image G p (c, i) := rfl

theorem divisor_surjective (c : p.primesOver B) :
    Function.Surjective (divisor G p c (I := I)) := by
  intro d
  obtain ⟨m, hm⟩ := push_surjective G c ((equivOfEquiv (pointEquiv G p)).symm d)
  exact ⟨m, (divisor_eq G p c m).trans (by rw [hm, AddEquiv.apply_symm_apply])⟩

theorem unramified_divisor (c : p.primesOver B) (h : ∀ g : G, g • c = c → g = 1)
    (m : Words I) :
    equivOfEquiv (unramifiedEquiv G c h)
      ((equivOfEquiv (pointEquiv G p)).symm (divisor G p c m)) = m := by
  rw [divisor_eq, AddEquiv.symm_apply_apply, unramified_push]

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]

theorem branch_divisor (c : p.primesOver B) (b : Branch T) (s : G)
    (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hs : ∀ i, s • i = b.s i)
    (m : Words (Fin n)) :
    equivOfEquiv (branchEquiv G c b s h hs)
      ((equivOfEquiv (pointEquiv G p)).symm (divisor G p c m)) = b.push m := by
  rw [divisor_eq, AddEquiv.symm_apply_apply, branch_push]

end Affine
end Liu1912.Fibre
