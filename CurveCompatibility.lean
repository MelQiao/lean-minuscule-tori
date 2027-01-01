module

public import CurveRealization
public import CurveInvert

/-! The actual divisor is taken on the quotient curve before any
labelled pullback. Compare it to the exact input of Transfer.Induces. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic FreeAbelianGroup
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {y : Y} {π : X ⟶ Spec (.of ℂ)}
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {E : Type} [CommRing E] [Algebra K E]

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  {s : G} {b : Branch T}
  (H : Reflected ρ f hf (Fin n) y π d dc s) (hs : ∀ j, s • j = b.s j)

variable (M : Presentation ρ f hf (Fin n) y dc K E)
  [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
  (w : ∀ z : Points (toBase ρ f hf (Fin n)) (f y), completedAt z.val ≃+* O)
  {R : Type} [CommRing R] [Algebra K R] (W : Weil R E)
  (S : Source b R)
  (hS : ∀ j, S.split (mon _ (FreeAbelianGroup.of j)) = (W.coordinate (M.σ j)).val)

include hS in
theorem Presentation.induces_iff {A D : Type} [CommRing A] [Algebra K A] [AddCommGroup D]
    {T₀ : AffineTorus b A D} (φ : Transfer T₀ S)
    (ψ : b.Div →+ (D ⧸ T₀.integral)) :
    φ.Induces ψ ↔ ∀ q : R →ₐ[K] K,
      ψ ((equivOfEquiv (H.points b hs)).symm (CurveFibre.valuation M.e w (W.points q))) =
        QuotientAddGroup.mk' T₀.integral (φ.onPoints q) := by
  constructor
  · exact fun hψ q => Presentation.induced H hs M w W S hS φ hψ q
  · intro h q z hz
    have he : z = (equivOfEquiv (H.points b hs)).symm (CurveFibre.valuation M.e w (W.points q)) := by
      apply (FreeAbelianGroup.equivFinsupp _).injective
      ext y'
      induction y' using Quotient.inductionOn with
      | _ j =>
        change toFinsupp z (b.proj j) = toFinsupp _ (b.proj j)
        have hh := (hz j).symm.trans (Presentation.pullOrder H hs M w W S hS q j)
        simp only [Branch.pullOrder] at hh
        split at hh <;> omega
    rw [he]
    exact h q

theorem Presentation.reindexed_onto : Function.Surjective
    (fun q : R →ₐ[K] K => (equivOfEquiv (H.points b hs)).symm
      (CurveFibre.valuation M.e w (W.points q))) :=
  (equivOfEquiv (H.points b hs)).symm.surjective.comp
    ((valuation_onto M.e w).comp W.points.surjective)

section
variable {F E' : Type} [Field F] [Algebra F L] [CommRing E'] [Algebra F E']
  (P : Presentation ρ f hf I y dc F E')
  (sep : ∀ a b, (∀ j, P.σ j a = P.σ j b) → a = b)
local notation "l" => (toBase ρ f hf I)

include sep in
theorem Presentation.scalars (τ : completedAt (f y) →+* F)
    (hτ : ∀ a, algebraMap F L (τ a) = (dc (stalkPull f y a) : L))
    (a : completedAt (f y)) :
    P.e (algebraMap F E' (τ a)) = regular l (f y) (basePull l (f y) a) := by
  apply P.e.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply sep
  intro j
  rw [AlgHom.commutes, P.pull, hτ, read_eq]
  exact congrArg (fun z => (dc z : L)) (label_base_pull ρ f hf y j a).symm

theorem Presentation.ramified_scalars (Q : Presentation ρ f hf I y dc K E)
    (J : Reflected ρ f hf I y π d dc s)
    (a : completedAt (f y)) (C : ∀ x, dc (stalkPull f y x) = discBaseChange (d x)) :
    Q.e (algebraMap K E (LocalFactors.baseDisc (d a))) = regular l (f y) (basePull l (f y) a) := by
  apply Presentation.scalars Q (fun _ _ => Q.ramified_ext J) (LocalFactors.baseDisc.comp d.toRingHom)
  intro x
  rw [C, coe_discBaseChange]
  rfl

theorem Presentation.ordinary_scalars {D : Type} [CommRing D] [Algebra L D]
    (Q : Presentation ρ f hf I y dc L D) (J : Ordinary ρ f hf I y π d dc)
    (a : completedAt (f y)) (C : ∀ x, dc (stalkPull f y x) = d x) :
    Q.e (algebraMap L D (d a : L)) = regular l (f y) (basePull l (f y) a) := by
  apply Presentation.scalars Q (fun _ _ => Q.ordinary_ext J)
    ((HahnSeries.ofPowerSeries ℤ ℂ).comp d.toRingHom)
  intro x
  rw [C]
  rfl

end

end Liu1912.CurveQuotient

namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Quadratic

theorem invert_completed {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X}
    {E D : Type} [CommRing E] [CommRing D]
    (J : Ideal D)
    (M : E ≃+* Meromorphic l x) (F : AdicCompletion J D ≃+* Functions l x) (t : Functions l x)
    (ht : letI := (regular l x).toAlgebra
          IsLocalization.Away t (Meromorphic l x)) :
    letI := (M.symm.toRingHom.comp ((regular l x).comp F.toRingHom)).toAlgebra
    IsLocalization.Away (F.symm t) E := by
  let _ := (regular l x).toAlgebra
  have h := (IsLocalization.isLocalization_iff_of_base_ringEquiv
    (Submonoid.powers t) (Meromorphic l x) F.symm).mp ht
  rw [Submonoid.map_powers] at h
  let _ := ((regular l x).comp F.toRingHom).toAlgebra
  exact (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers (F.symm t)) M.symm).mp h
end Liu1912.CurveFibre
