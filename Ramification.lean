module

public import Divisors

/-! Proposition 19.13, Step 2, pp. 286–288. Work in splitting coordinates.
U denotes the multiplicative group of the splitting field written additively.
The local hypotheses concern the field and reflection, not the kernel of ψ. -/

@[expose] public section
namespace Liu1912
open FreeAbelianGroup

variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k}
variable {U : Type} [AddCommGroup U]

structure Disc (U : Type) [AddCommGroup U] where
  sigma : U →+ U
  square : Function.Involutive sigma
  ord : U →+ ℤ
  invariant : ∀ a, ord (sigma a) = ord a
  u : U
  uniformizer : ord u = 1

structure Branch (B : Table n r k) where
  localData : B.LocalData
  s : Fin n → Fin n
  reflection : B.Reflection s

namespace Branch
variable (b : Branch B)

theorem inv : Function.Involutive b.s := by
  obtain ⟨H, s, hs⟩ := b
  change Function.Involutive s
  induction hs with
  | simple i => exact H.invol i
  | @conj i w _ ih =>
    intro x
    simp only [Function.comp_apply, H.invol, ih _]

def orbit : Setoid (Fin n) where
  r x y := x = y ∨ x = b.s y
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro x y (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (b.inv y).symm
    · rintro x y z (rfl | rfl) h
      · exact h
      · rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (b.inv z)

abbrev Point := Quotient b.orbit
def proj (x : Fin n) : b.Point := Quotient.mk b.orbit x

theorem proj_eq (x y : Fin n) : b.proj x = b.proj y ↔ x = y ∨ x = b.s y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := b.orbit) h⟩

abbrev Div := Words b.Point
def push : Words (Fin n) →+ b.Div := map b.proj

theorem onto : Function.Surjective b.push := by
  intro d
  induction d using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of y =>
    induction y using Quotient.inductionOn with
    | _ x => exact ⟨of x, map_of_apply x⟩
  | neg x ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨-m, by rw [map_neg, hm]⟩
  | add x y ih jh =>
    obtain ⟨m, rfl⟩ := ih
    obtain ⟨l, rfl⟩ := jh
    exact ⟨m + l, map_add _ _ _⟩

theorem degree_push (m : Words (Fin n)) : degree (b.push m) = degree m :=
  on_letters (degree.comp b.push) degree (by intro x; simp [push]) m

theorem fixed (m : Words (Fin n)) : b.push (map b.s m) = b.push m := by
  refine on_letters (b.push.comp (map b.s)) b.push ?_ m
  intro x
  have h := (b.proj_eq (b.s x) x).mpr (Or.inr rfl)
  simp [push, h]

/-- All integral characters of the lattice presented by F / Rel. -/
def characters (B : Table n r k) : AddSubgroup (Words (Fin n) →+ ℤ) where
  carrier := {χ | ∀ m, B.data.value m = 0 → χ m = 0}
  zero_mem' := by intro m _; rfl
  add_mem' := by intro a d ha hd m hm; rw [AddMonoidHom.add_apply, ha m hm, hd m hm, add_zero]
  neg_mem' := by intro a ha m hm; rw [AddMonoidHom.neg_apply, ha m hm, neg_zero]

theorem separate (m : Words (Fin n)) :
    (∀ χ : characters B, χ.val m = 0) ↔ B.data.value m = 0 := by
  refine ⟨fun h => ?_, fun hm χ => χ.property m hm⟩
  funext i
  let f : Words (Fin n) →+ ℤ := AddMonoidHom.mk' (fun l => B.data.value l i)
    (by intro l t; rw [map_add]; rfl)
  exact h ⟨f, by intro l hl; change B.data.value l i = 0; rw [hl]; rfl⟩

def act (χ : characters B) : characters B :=
  ⟨χ.val.comp (map b.s), fun m hm =>
    χ.property _ (Fibres.reflection_preserves b.s b.reflection m hm)⟩

/-- Equivariant split torus points, in additive notation. -/
def torus (D : Disc U) : AddSubgroup (characters B →+ U) where
  carrier := {a | ∀ χ, a (b.act χ) = D.sigma (a χ)}
  zero_mem' := by intro χ; exact (map_zero _).symm
  add_mem' := by
    intro a d ha hd χ
    rw [AddMonoidHom.add_apply, ha χ, hd χ, AddMonoidHom.add_apply, map_add]
  neg_mem' := by
    intro a ha χ
    rw [AddMonoidHom.neg_apply, ha χ, AddMonoidHom.neg_apply, map_neg]

variable (D : Disc U)

def orders : b.torus D →+ (characters B → ℤ) :=
  AddMonoidHom.mk' (fun a χ => D.ord (a.val χ)) (by
    intro a d; funext χ; exact map_add D.ord _ _)

abbrev Q := b.torus D ⧸ (b.orders D).ker

def reduce : b.torus D →+ b.Q D := QuotientAddGroup.mk' (b.orders D).ker

theorem reduce_eq (a d : b.torus D) :
    b.reduce D a = b.reduce D d ↔ b.orders D a = b.orders D d := by
  rw [← sub_eq_zero, ← map_sub, reduce, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

/-- Character product on p. 287 in the coordinates of Construction 19.3(3).
Here zsmul denotes integer power. -/
def product (f : Fin n → U) (hf : ∀ j, f (b.s j) = D.sigma (f j)) : b.torus D := by
  let a : characters B →+ U := AddMonoidHom.mk'
    (fun χ => ∑ j, χ.val (of j) • f j) (by
      intro χ η
      simp only [AddSubgroup.coe_add, AddMonoidHom.add_apply, add_smul, Finset.sum_add_distrib])
  refine ⟨a, ?_⟩
  intro χ
  change (∑ j, χ.val (map b.s (of j)) • f j) = D.sigma (∑ j, χ.val (of j) • f j)
  rw [map_sum, ← Equiv.sum_comp (b.inv.toPerm b.s) (fun j => D.sigma (χ.val (of j) • f j))]
  apply Finset.sum_congr rfl
  intro j _
  change χ.val (map b.s (of j)) • f j = D.sigma (χ.val (of (b.s j)) • f (b.s j))
  rw [map_of_apply, hf, map_zsmul, D.square _]

theorem product_order (f : Fin n → U) (hf : ∀ j, f (b.s j) = D.sigma (f j))
    (χ : characters B) : b.orders D (b.product D f hf) χ =
      ∑ j, χ.val (of j) • D.ord (f j) := by
  change D.ord (∑ j, χ.val (of j) • f j) = _
  simp only [map_sum, map_zsmul]

/-- Start with a splitting uniformizer on one sheet and take its conjugate on
the other. On a singleton these factors multiply to the norm. -/
def param (x j : Fin n) : U :=
  (if j = x then D.u else 0) + (if j = b.s x then D.sigma D.u else 0)

theorem equivariant (x j : Fin n) : b.param D x (b.s j) = D.sigma (b.param D x j) := by
  have h : b.s j = x ↔ j = b.s x := by
    constructor
    · rintro rfl; exact (b.inv j).symm
    · rintro rfl; exact b.inv x
  simp only [param, h, b.inv.injective.eq_iff, map_add, apply_ite D.sigma, map_zero, D.square _]
  rw [add_comm]

theorem off (x j : Fin n) (h : b.proj j ≠ b.proj x) : b.param D x j = 0 := by
  rw [ne_eq, b.proj_eq, not_or] at h
  simp [param, h.1, h.2]

theorem singleton (x : Fin n) (hx : b.s x = x) : D.ord (b.param D x x) = 2 := by
  simp [param, hx, D.invariant, D.uniformizer]

theorem pair (x : Fin n) (hx : b.s x ≠ x) :
    D.ord (b.param D x x) = 1 ∧ D.ord (b.param D x (b.s x)) = 1 := by
  simp [param, hx, Ne.symm hx, D.invariant, D.uniformizer]

def image (x : Fin n) : b.torus D := b.product D (b.param D x) (b.equivariant D x)

theorem image_order (x : Fin n) (χ : characters B) :
    b.orders D (b.image D x) χ = χ.val (of x) + χ.val (of (b.s x)) := by
  rw [image, product_order]
  simp only [param, map_add, apply_ite D.ord, map_zero, D.invariant, D.uniformizer,
    smul_add, smul_ite, smul_zero, Finset.sum_add_distrib]
  simp

/-- Includes every unit modification of the pulled-back local parameter. -/
theorem independent (x : Fin n) (f : Fin n → U) (hf : ∀ j, f (b.s j) = D.sigma (f j))
    (ho : ∀ j, D.ord (f j) = D.ord (b.param D x j)) :
    b.reduce D (b.product D f hf) = b.reduce D (b.image D x) := by
  rw [reduce_eq]
  funext χ
  simp only [image, product_order, ho]

theorem units (f : Fin n → U) (hf : ∀ j, f (b.s j) = D.sigma (f j))
    (ho : ∀ j, D.ord (f j) = 0) : b.reduce D (b.product D f hf) = 0 := by
  rw [← map_zero (b.reduce D), reduce_eq, map_zero]
  funext χ
  simp [product_order, ho]

def psi : b.Div →+ b.Q D :=
  lift (Quotient.lift (s := b.orbit) (fun x => b.reduce D (b.image D x)) (by
    intro x y h
    change x = y ∨ x = b.s y at h
    rcases h with rfl | rfl
    · rfl
    · rw [reduce_eq]
      funext χ
      rw [image_order, image_order, b.inv y, add_comm]))

def representative : Words (Fin n) →+ b.torus D := lift (b.image D)

theorem psi_push (m : Words (Fin n)) :
    b.psi D (b.push m) = b.reduce D (b.representative D m) := by
  refine on_letters ((b.psi D).comp b.push) ((b.reduce D).comp (b.representative D)) ?_ m
  intro x
  simp only [AddMonoidHom.comp_apply, push, map_of_apply, psi, lift_apply_of, representative]
  rfl

theorem valuation (m : Words (Fin n)) (χ : characters B) :
    b.orders D (b.representative D m) χ = χ.val (m + map b.s m) := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => rw [representative, lift_apply_of, image_order, map_of_apply, map_add]
  | neg x ih => rw [map_neg, map_neg, Pi.neg_apply, ih, map_neg, ← neg_add, map_neg]
  | add x y ih jh =>
    rw [map_add, map_add, Pi.add_apply, ih, jh, map_add (map b.s), add_add_add_comm x y, ← map_add χ.val]

theorem test (m : Words (Fin n)) : b.psi D (b.push m) = 0 ↔
    B.data.value m + B.data.value (map b.s m) = 0 := by
  rw [psi_push, reduce, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_ker, ← map_add, ← separate, funext_iff]
  simp only [valuation, Pi.zero_apply]

theorem kernel : (b.psi D).ker = B.data.rel.map b.push := by
  apply le_antisymm
  · intro d hd
    obtain ⟨m, rfl⟩ := b.onto d
    exact Table.correct b.localData b.s b.reflection b.push b.fixed m ((b.test D m).mp hd)
  · rintro _ ⟨m, hm, rfl⟩
    change B.data.value m = 0 at hm
    exact (b.test D m).mpr (by
      rw [Fibres.reflection_preserves b.s b.reflection m hm, hm, add_zero])

/-- Pullback of a divisor coefficient to the splitting disc. -/
noncomputable def pullOrder (d : b.Div) (j : Fin n) : ℤ :=
  (if b.s j = j then 2 else 1) * toFinsupp d (b.proj j)

theorem param_order (x j : Fin n) :
    D.ord (b.param D x j) = b.pullOrder (of (b.proj x)) j := by
  classical
  rw [pullOrder, toFinsupp_of, Finsupp.single_apply]
  by_cases h : b.proj j = b.proj x
  · rw [ite_eq_left h.symm, mul_one]
    rcases (b.proj_eq j x).mp h with rfl | rfl
    · split
      next he => exact b.singleton D j he
      next he => exact (b.pair D j he).1
    · by_cases hx : b.s x = x
      · rw [hx, ite_eq_left hx]; exact b.singleton D x hx
      · rw [ite_eq_right (by rw [b.inv x]; exact Ne.symm hx)]
        exact (b.pair D x hx).2
  · rw [ite_eq_right (Ne.symm h), mul_zero, b.off D x j h, map_zero]

def series : Words (Fin n) →+ (Fin n → U) := lift (b.param D)

theorem series_equivariant (m : Words (Fin n)) (j : Fin n) :
    b.series D m (b.s j) = D.sigma (b.series D m j) := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => rw [series, lift_apply_of, equivariant]
  | neg x ih => simp only [map_neg, Pi.neg_apply, ih]
  | add x y ih jh => simp only [map_add, Pi.add_apply, ih, jh]

theorem series_order (m : Words (Fin n)) (j : Fin n) :
    D.ord (b.series D m j) = b.pullOrder (b.push m) j := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp [pullOrder]
  | of x => rw [series, lift_apply_of, push, map_of_apply, param_order]
  | neg x ih => simp [ih, pullOrder]
  | add x y ih jh => simp [ih, jh, pullOrder, mul_add]

theorem series_product (m : Words (Fin n)) :
    b.product D (b.series D m) (b.series_equivariant D m) = b.representative D m := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro χ
  change (∑ j, χ.val (of j) • b.series D m j) = (b.representative D m).val χ
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => rw [series, lift_apply_of, representative, lift_apply_of]; rfl
  | neg x ih => simp [smul_neg, ih]
  | add x y ih jh => simp [smul_add, Finset.sum_add_distrib, ih, jh]

/-- Every divisor has equivariant splitting data, including arbitrary poles. -/
theorem realize (d : b.Div) :
    ∃ f : Fin n → U, (∀ j, f (b.s j) = D.sigma (f j)) ∧
      ∀ j, D.ord (f j) = b.pullOrder d j := by
  obtain ⟨m, rfl⟩ := b.onto d
  exact ⟨b.series D m, b.series_equivariant D m, b.series_order D m⟩

/-- The divisor map agrees with the character product on every representative. -/
theorem descent (d : b.Div) (f : Fin n → U) (hf : ∀ j, f (b.s j) = D.sigma (f j))
    (ho : ∀ j, D.ord (f j) = b.pullOrder d j) :
    b.reduce D (b.product D f hf) = b.psi D d := by
  obtain ⟨m, rfl⟩ := b.onto d
  rw [psi_push, ← series_product, reduce_eq]
  funext χ
  simp only [product_order, ho, series_order]

/-- Supply the ramified alternative of Fibres.test using inclusions of the
local divisor group and the local summand of the global target. -/
theorem global_test {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (i : b.Div →+ A) (j : b.Q D →+ G) (hj : Function.Injective j)
    (g : A →+ G) (square : ∀ d, g (i d) = j (b.psi D d)) :
    let f := i.comp b.push
    ∃ s, B.Reflection s ∧ (∀ m, f (map s m) = f m) ∧
      ∀ m, g (f m) = 0 ↔ B.data.value m + B.data.value (map s m) = 0 := by
  refine ⟨b.s, b.reflection, fun m => congrArg i (b.fixed m), ?_⟩
  intro m
  rw [AddMonoidHom.comp_apply, square, ← map_zero j, hj.eq_iff, test]

end Branch
end Liu1912
