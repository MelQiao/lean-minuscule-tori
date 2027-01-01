module

public import CurveStalkIndex
public import CurveQuotientLocal

/-! Exact equalities of extended maximal ideals for the two actual
morphisms through a label, before completion. The indices are listed
from the base to the quotient and then to the cameral curve. -/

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

local notation "P" => (toBase ρ f hf I)

open IsLocalRing

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian (quotient ρ f hf I)]

def Indices (ρ : G →* Aut Y) (f : Y ⟶ X) [IsAffineHom f]
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (y : Y) (j : I) (m n : ℕ) : Prop :=
  let a := label ρ f hf j
  let q := maximalIdeal ((quotient ρ f hf I).presheaf.stalk (a y))
  (maximalIdeal (X.presheaf.stalk (f y))).map
    (pointPull (toBase ρ f hf I) (label_over ρ f hf y j)) = q ^ m ∧
  q.map (a.stalkMap y).hom = maximalIdeal (Y.presheaf.stalk y) ^ n

theorem TwoMaps.indices {j : I} {l r : O →+* O} {m n : ℕ}
    (H : TwoMaps ρ f hf y j π d dc l r)
    (hl : l PowerSeries.X = PowerSeries.X ^ m)
    (hr : r PowerSeries.X = PowerSeries.X ^ n) :
    Indices ρ f hf y j m n := by
  obtain ⟨_, _, lower, upper⟩ := H
  exact ⟨point_index P (label_over ρ f hf y j) hl lower, stalk_index _ hr upper⟩

theorem Reflected.stalks {s : G} (H : Reflected ρ f hf I y π d dc s) (j : I) :
    (s • j = j → Indices ρ f hf y j 1 2) ∧
    (s • j ≠ j → Indices ρ f hf y j 2 1) :=
  ⟨fun h => (H.fixed j h).indices identity_X discBaseChange_X,
   fun h => (H.moved j h).indices discBaseChange_X identity_X⟩

theorem Ordinary.stalks (H : Ordinary ρ f hf I y π d dc) (j : I) :
    Indices ρ f hf y j 1 1 :=
  (H.maps j).indices identity_X identity_X

end Liu1912.CurveQuotient

