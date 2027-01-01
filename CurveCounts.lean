module

public import CurveQuotientTest
public import CurveWeights

/-! A cross-check with the two numerical cases in Lemma 19.4(3).
Count ramification using an equation in the quotient stalk. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

variable {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O}
  {dc : completedAt y ≃+* O}

def IndexTwo {Z : Scheme.{0}} (l : Z ⟶ X) {x : X} (t : completedAt x)
    (z : Points l x) : Prop :=
  ∃ v : completedAt z.val, Irreducible v ∧ completedPull l z.property t = v ^ 2

local notation "P" => (toBase ρ f hf I)

variable {s : G} (t : completedAt (f y)) (ht : d t = PowerSeries.X)

include ht in
theorem Reflected.index (H : Reflected ρ f hf I y π d dc s) (j : I) :
    IndexTwo P t (atLabel ρ f hf y j) ↔ s • j ≠ j := by
  constructor
  · rintro ⟨v, hir, hv⟩ hj
    obtain ⟨e, _, down, _⟩ := H.fixed j hj
    have hu : Irreducible (completedPull P (label_over ρ f hf y j) t) := by
      rw [← MulEquiv.irreducible_iff e, down, RingHom.id_apply, ht]
      exact PowerSeries.irreducible_X
    rw [pow_two] at hv
    have hv' := hu.isUnit_or_isUnit hv
    exact hir.not_isUnit (hv'.elim id id)
  · intro hj
    obtain ⟨e, _, down, _⟩ := H.moved j hj
    refine ⟨e.symm PowerSeries.X, PowerSeries.irreducible_X.map e.symm, e.injective ?_⟩
    have h : discBaseChange (d t) = e (e.symm PowerSeries.X ^ 2) := by
      rw [ht, discBaseChange_X, map_pow, RingEquiv.apply_symm_apply]
    exact (down t).trans h

include ht in
theorem Reflected.counts (H : Reflected ρ f hf I y π d dc s) :
    Nat.card {z : Points P (f y) // ¬IndexTwo P t z} = Nat.card {j : I // s • j = j} ∧
    Nat.card I = Nat.card (Points P (f y)) + Nat.card {z : Points P (f y) // IndexTwo P t z} ∧
    Nat.card (Points P (f y)) = Nat.card {z : Points P (f y) // ¬IndexTwo P t z} +
      Nat.card {z : Points P (f y) // IndexTwo P t z} := by
  simpa only [not_not] using Table.count_support (atLabel ρ f hf y) (s • ·)
    (fun z => ¬IndexTwo P t z) H.onto H.same (fun j => by rw [H.index t ht]; simp)


include ht in
theorem Reflected.count_D4 [MulAction G (Fin 24)]
    (H : Reflected ρ f hf (Fin 24) y π d dc s)
    (hr : D4.table.Reflection (s • ·)) :
    let l := toBase ρ f hf (Fin 24)
    Nat.card (Points l (f y)) = 18 ∧
    Nat.card {z : Points l (f y) // IndexTwo l t z} = 6 ∧
    Nat.card {z : Points l (f y) // ¬IndexTwo l t z} = 12 := by
  obtain ⟨a, b, c⟩ := H.counts t ht
  have e : Nat.card {j : Fin 24 // s • j = j} = 12 := Table.fixed_D4 hr
  rw [Nat.card_fin] at b
  dsimp only
  omega

include ht in
theorem Reflected.count_E6 [MulAction G (Fin 54)]
    (H : Reflected ρ f hf (Fin 54) y π d dc s)
    (hr : E6.table.Reflection (s • ·)) :
    let l := toBase ρ f hf (Fin 54)
    Nat.card (Points l (f y)) = 42 ∧
    Nat.card {z : Points l (f y) // IndexTwo l t z} = 12 ∧
    Nat.card {z : Points l (f y) // ¬IndexTwo l t z} = 30 := by
  obtain ⟨a, b, c⟩ := H.counts t ht
  have e : Nat.card {j : Fin 54 // s • j = j} = 30 := Table.fixed_E6 hr
  rw [Nat.card_fin] at b
  dsimp only
  omega


end Liu1912.CurveQuotient
