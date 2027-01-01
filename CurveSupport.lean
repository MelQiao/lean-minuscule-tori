module

public import CurveQuotientMove
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Divisors supported over a closed point embed in the free group on
the closed points of the curve, with the same degree over the complex field. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre FreeAbelianGroup

variable {X Z : Scheme.{0}} (l : Z ⟶ X) [AlgebraicGeometry.IsFinite l] {x : X} (hx : IsClosed {x})

include hx in
theorem support_closed (z : Points l x) : IsClosed {z.val} :=
  isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr z.property)
    (l.isDiscrete_preimage_singleton x) (hx.preimage l.continuous)

def inclusion (hx : IsClosed {x}) (z : Points l x) : {w : Z // IsClosed {w}} :=
  ⟨z.val, support_closed l hx z⟩

theorem inject_div :
    Function.Injective (FreeAbelianGroup.map (inclusion l hx)) := by
  classical
  let g (z : {w : Z // IsClosed {w}}) : Words (Points l x) :=
    if h : l z.val = x then of (⟨z.val, h⟩ : Points l x) else 0
  suffices Function.LeftInverse (lift g) (FreeAbelianGroup.map (inclusion l hx)) from
    this.injective
  intro d
  refine on_letters ((lift g).comp (FreeAbelianGroup.map (inclusion l hx)))
    (AddMonoidHom.id _) ?_ d
  intro z
  simp [g, inclusion, z.property]

theorem degree_closed (m : Words (Points l x)) :
    degree (FreeAbelianGroup.map (inclusion l hx) m) = degree m :=
  on_letters (degree.comp (FreeAbelianGroup.map (inclusion l hx))) degree
    (by intro i; simp) m

theorem finite_support : Finite (Points l x) := (l.finite_preimage_singleton x).to_subtype

end Liu1912.CurveFibre

namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre FreeAbelianGroup
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite I]

variable [IsAffineHom f] (y : Y)

theorem degree_div (m : Words I) :
    degree (divisor ρ f hf y rfl m) = degree m :=
  on_letters (degree.comp (divisor ρ f hf y rfl)) degree
    (by intro i; simp [divisor]) m

theorem label_onto_iff [Nonempty I] :
    Function.Surjective (atLabel ρ f hf (I := I) y) ↔
      ∀ w : Y, f w = f y → ∃ g : G, (ρ g).asIso.hom w = y := by
  constructor
  · intro ha w hw
    obtain ⟨j⟩ := ‹Nonempty I›
    obtain ⟨i, hi⟩ := ha (mark ρ f hf w hw j)
    obtain ⟨g, hg, _⟩ := (label_eq ρ f hf y w i j).mp (congrArg Subtype.val hi)
    exact ⟨g, hg⟩
  · intro ht z
    obtain ⟨w, j, hw, hj⟩ := exists_label ρ f hf z.val
    obtain ⟨g, hg⟩ := ht w (hw.trans z.property)
    exact ⟨g • j, Subtype.ext (((label_eq ρ f hf y w (g • j) j).mpr ⟨g, hg, rfl⟩).trans hj)⟩

theorem div_onto (h : Function.Surjective (atLabel ρ f hf (I := I) y)) :
    Function.Surjective (divisor ρ f hf (I := I) y rfl) := by
  obtain ⟨s, hs⟩ := h.hasRightInverse
  intro d
  refine ⟨FreeAbelianGroup.map s d, ?_⟩
  rw [divisor, ← map_comp_apply, show mark ρ f hf y rfl ∘ s = id from funext hs, map_id_apply]

end Liu1912.CurveQuotient
