module

public import CurveSupport
public import CurveQuotientTest

/-! Divisors on the actual quotient. The group on the fibre is precisely
the subgroup of divisors with zero coefficients away from it. The label
map agrees with addition over reflection orbits. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory FreeAbelianGroup

variable {X Z : Scheme.{0}} (l : Z ⟶ X) [AlgebraicGeometry.IsFinite l] {x : X} (hx : IsClosed {x})


theorem inclusion_coeff (d : Words (Points l x)) (z : Points l x) :
    toFinsupp (FreeAbelianGroup.map (inclusion l hx) d) (inclusion l hx z) = toFinsupp d z := by
  classical
  have := finite_support l (x := x)
  let _ := Fintype.ofFinite (Points l x)
  rw [Fibre.map_coeff, Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    apply ite_eq_right
    intro e
    exact hw (Subtype.ext (congrArg (fun x : {w : Z // IsClosed {w}} => x.val) e))
  · simp

theorem outside_coeff (d : Words (Points l x)) (z : {w : Z // IsClosed {w}}) (hz : l z.val ≠ x) :
    toFinsupp (FreeAbelianGroup.map (inclusion l hx) d) z = 0 := by
  classical
  have := finite_support l (x := x)
  let _ := Fintype.ofFinite (Points l x)
  rw [Fibre.map_coeff]
  refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
  intro h
  subst z
  exact hz i.property

theorem supported_iff (a : Words {w : Z // IsClosed {w}}) :
    (∃ d : Words (Points l x), FreeAbelianGroup.map (inclusion l hx) d = a) ↔
    ∀ z : {w : Z // IsClosed {w}}, l z.val ≠ x → toFinsupp a z = 0 := by
  classical
  constructor
  · rintro ⟨d, rfl⟩
    exact outside_coeff l hx d
  · intro h
    have := finite_support l (x := x)
    let _ := Fintype.ofFinite (Points l x)
    let v := fun z : Points l x => toFinsupp a (inclusion l hx z)
    let d := Finsupp.toFreeAbelianGroup (Finsupp.equivFunOnFinite.symm v)
    refine ⟨d, (equivFinsupp _).injective ?_⟩
    ext z
    change toFinsupp (FreeAbelianGroup.map (inclusion l hx) d) z = toFinsupp a z
    by_cases hz : l z.val = x
    · let t : Points l x := ⟨z.val, hz⟩
      have e : z = inclusion l hx t := rfl
      rw [e, inclusion_coeff]
      simp only [d, toFinsupp_toFreeAbelianGroup]
      exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v) t
    · rw [outside_coeff l hx d z hz, h z hz]

end Liu1912.CurveFibre


namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic FreeAbelianGroup
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {n : ℕ} [MulAction G (Fin n)] [Finite G] [IsAffineHom f]

variable {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O}
  {dc : completedAt y ≃+* O}

local notation "P" => (toBase ρ f hf (Fin n))

def Ordinary.points (H : Ordinary ρ f hf (Fin n) y π d dc) :
    Fin n ≃ Points P (f y) :=
  Equiv.ofBijective _ H.bijective

theorem Ordinary.divisors (H : Ordinary ρ f hf (Fin n) y π d dc) (m : Words (Fin n)) :
    (equivOfEquiv H.points).symm (divisor ρ f hf y rfl m) = m :=
  (equivOfEquiv H.points).symm_apply_apply m

variable {s : G} {r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}
  (H : Reflected ρ f hf (Fin n) y π d dc s) (b : Branch T) (hs : ∀ j, s • j = b.s j)

/-- Actual point corresponding to one abstract reflection orbit. -/
def Reflected.points (H : Reflected ρ f hf (Fin n) y π d dc s)
    (b : Branch T) (hs : ∀ j, s • j = b.s j) : b.Point ≃ Points P (f y) :=
  (Quotient.congrRight (r := b.orbit) (r' := Setoid.ker (atLabel ρ f hf y))
    fun i j => by
      change (i = j ∨ i = b.s j) ↔ atLabel ρ f hf y i = atLabel ρ f hf y j
      rw [H.same, hs]).trans (Setoid.quotientKerEquivOfSurjective _ H.onto)

theorem Reflected.points_proj (j : Fin n) :
    H.points b hs (b.proj j) = atLabel ρ f hf y j := rfl

theorem Reflected.divisors (m : Words (Fin n)) :
    (equivOfEquiv (H.points b hs)).symm (divisor ρ f hf y rfl m) = b.push m := by
  apply (equivOfEquiv (H.points b hs)).injective
  rw [AddEquiv.apply_symm_apply]
  change FreeAbelianGroup.map _ m = FreeAbelianGroup.map _
    (FreeAbelianGroup.map b.proj m)
  rw [← map_comp_apply]
  rfl

end Liu1912.CurveQuotient

