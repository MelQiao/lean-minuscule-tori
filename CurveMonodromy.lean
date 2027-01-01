module

public import CurveIntegralLift

/-! Recover the stabilizer from a point over the quadratic field
on the generic cover. The point has no specified centre. In particular
no ramification index or formal chart upstairs is part of the input. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic IsLocalRing
open scoped Pointwise

variable {G J : Type} [Group G]

theorem small_stabilizer [Finite G] [MulAction G J] {j : J} {s : G}
    (hn : s ≠ 1) (he : s • j = j) (hc : Nat.card (MulAction.stabilizer G j) ≤ 2) :
    ∀ g : G, g • j = j ↔ g = 1 ∨ g = s := by
  let r : MulAction.stabilizer G j := ⟨s, he⟩
  have hr : r ≠ 1 := fun e => hn (congrArg Subtype.val e)
  have hn' : Nat.card (MulAction.stabilizer G j) ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp h
    exact hr ((ha r).trans (ha 1).symm)
  have hpos := Nat.card_pos (α := MulAction.stabilizer G j)
  have h₂ : Nat.card (MulAction.stabilizer G j) = 2 := by omega
  have h := (Nat.card_eq_two_iff' (1 : MulAction.stabilizer G j)).mp h₂
  intro g
  constructor
  · intro hg
    by_cases h' : g = 1
    · exact .inl h'
    exact .inr (congrArg Subtype.val (h.unique (y₁ := ⟨g, hg⟩)
      (fun e => h' (congrArg Subtype.val e)) hr))
  · rintro (rfl | rfl)
    · exact one_smul _ _
    · exact he

theorem move_stabilizer [MulAction G J] {j : J} {s : G}
    (h : ∀ g : G, g • j = j ↔ g = 1 ∨ g = s) (k g : G) :
    g • (k • j) = k • j ↔ g = 1 ∨ g = k * s * k⁻¹ := by
  have e : g • (k • j) = k • j ↔ (k⁻¹ * g * k) • j = j := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  rw [e, h, ← eq_mul_inv_iff_mul_eq, ← eq_mul_inv_iff_mul_eq (a := k⁻¹ * g) (c := k)]
  simp only [one_mul, inv_mul_eq_iff_eq_mul, mul_inv_cancel, mul_assoc]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal A)
  [MulSemiringAction G B] [SMulCommClass G A B] (s : G)

theorem fixes_centre (b : B →+* L) (hb : ∀ z, b (s⁻¹ • z) = twist (b z))
    (v : B →+* O) (he : ∀ z, (v z : L) = b z)
    (c : p.primesOver B) (hc : c.val = (maximalIdeal O).comap v) : s • c = c := by
  apply Subtype.ext
  ext z
  change z ∈ s • c.val ↔ z ∈ c.val
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hc]
  have hv : v (s⁻¹ • z) = discTwist (v z) :=
    HahnSeries.ofPowerSeries_injective ((he _).trans ((hb _).trans
      ((congrArg twist (he _).symm).trans (coe_discTwist _).symm)))
  change ¬ IsUnit (v (s⁻¹ • z)) ↔ ¬ IsUnit (v z)
  rw [hv, isUnit_map_iff]

variable [Finite G] [IsGaloisGroup G A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B] [Module.IsTorsionFree A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ B]
  [p.IsMaximal] (hp : p ≠ 0) (d : AdicCompletion p A ≃+* O)
  (b : B →+* L) (h : ∀ x, b (algebraMap A B x) = baseChange (chartMap p d x : L))
  (hn : s ≠ 1) (hb : ∀ z, b (s⁻¹ • z) = twist (b z))

include hp h hn hb in
theorem specialize_quadratic :
    ∃ (v : B →+* O) (c : p.primesOver B), (∀ z, (v z : L) = b z) ∧
      v.comp (algebraMap A B) = discBaseChange.comp (chartMap p d) ∧
      c.val = (maximalIdeal O).comap v ∧ c.val.ramificationIdx A = 2 ∧
      ∀ g : G, g • c = c ↔ g = 1 ∨ g = s := by
  obtain ⟨v, ⟨he, hv⟩, _⟩ := extend_integral (discBaseChange.comp (chartMap p d)) b
    (fun x => (h x).trans (coe_discBaseChange _).symm)
  let c : p.primesOver B := ⟨(maximalIdeal O).comap v, inferInstance, centre_lies p d v hv⟩
  have hs := fixes_centre p s b hb v he c rfl
  have h₂ := centre_bound p d v hv hp c rfl
  rw [ramificationIdx_eq_card_stabilizer G p c] at h₂
  have stab := small_stabilizer hn hs h₂
  exact ⟨v, c, he, hv, rfl, ramificationIdx_eq_two G p c s stab hn, stab⟩

end Liu1912.Curve
