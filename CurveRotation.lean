module

public import CurveDiscDeck
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A positive turn on the base gives the specified primitive rotation
in a tame coordinate on the cover. No analytic lifting theorem is needed. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Curve Quadratic

section
open PowerSeries

def turn (e : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / e)

theorem primitive_turn {e : ℕ} (he : 0 < e) : IsPrimitiveRoot (turn e) e :=
  Complex.isPrimitiveRoot_exp e he.ne'

def rotation (z : ℂ) (hz : z ≠ 0) : O ≃+* O :=
  RingEquiv.ofRingHom (rescale z) (rescale z⁻¹)
    (by rw [← rescale_mul, inv_mul_cancel₀ hz, rescale_one])
    (by rw [← rescale_mul, mul_inv_cancel₀ hz, rescale_one])

theorem rescale_expand {z : ℂ} {e : ℕ} (he : 0 < e) (hz : z ^ e = 1) (a : O) :
    rescale z (expand e he.ne' a) = expand e he.ne' a := by
  ext n
  rw [coeff_rescale]
  by_cases hn : e ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [pow_mul, hz, one_pow, one_mul]
  · rw [coeff_expand_of_not_dvd e he.ne' a hn, mul_zero]

end

variable {Y : Scheme.{0}} (y : Y)

theorem completed_id (a : completedAt y) :
    completedPull (𝟙 Y) (rfl : (𝟙 Y) y = y) a = a := by
  apply (openPull (𝟙 Y) (rfl : (𝟙 Y) y = y)).injective
  exact DFunLike.congr_fun (pull_comp (𝟙 Y) (𝟙 Y) (𝟙 Y) (Category.id_comp _)
    (rfl : (𝟙 Y) y = y) rfl rfl) a

variable {G : Type} [Group G] (ρ : G →* Aut Y) (dc : completedAt y ≃+* O)

theorem period_of_rotation (g : G) (hg : (ρ g).asIso.hom y = y) (ζ : ℂ)
    (h : ∀ z, dc (completedPull (ρ g).asIso.hom hg z) = PowerSeries.rescale ζ (dc z))
    (m : ℕ) (hm : g ^ m = 1) : ζ ^ m = 1 := by
  let _ := pointAction ρ
  have iter (n : ℕ) : ∃ hn : (ρ (g ^ n)).asIso.hom y = y, ∀ z,
      dc (completedPull (ρ (g ^ n)).asIso.hom hn z) = PowerSeries.rescale (ζ ^ n) (dc z) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, map_one, PowerSeries.rescale_one]
      exact ⟨rfl, fun z => congrArg dc (completed_id y z)⟩
    | succ n ih =>
      obtain ⟨hn, ih⟩ := ih
      have hgn : (ρ (g ^ (n + 1))).asIso.hom y = y := by
        change (g ^ (n + 1)) • y = y
        rw [pow_succ, mul_smul, show g • y = y from hg]
        exact hn
      have eq : (ρ g).asIso.hom ≫ (ρ (g ^ n)).asIso.hom = (ρ (g ^ (n + 1))).asIso.hom := by
        rw [pow_succ, map_mul]
        rfl
      refine ⟨hgn, fun z => ?_⟩
      rw [← DFunLike.congr_fun (pull_comp _ _ _ eq hn hg hgn) z, RingHom.comp_apply,
        h, ih, pow_succ, PowerSeries.rescale_mul, RingHom.comp_apply]
  have v := iter m
  rw [hm, map_one] at v
  obtain ⟨_, he⟩ := v
  have he' := he (dc.symm PowerSeries.X)
  change dc (completedPull (𝟙 Y) rfl _) = _ at he'
  rw [completed_id, RingEquiv.apply_symm_apply] at he'
  simpa using (congrArg (PowerSeries.coeff 1) he').symm

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [IsLocallyNoetherian Y] [Finite G] (π : X ⟶ Spec (.of ℂ)) [Smooth π]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  [IsSeparated (f ≫ π)] (hdim : topologicalKrullDim X = 1)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (he : EtaleOrbit f ρ)
  (hdc : ComplexDisc (f ≫ π) y dc)

include hdim hf he hdc in
theorem tame_rotation (d : completedAt (f y) ≃+* O)
    (hp : ∀ r, dc (stalkPull f y r) =
      PowerSeries.expand (inertiaSize ρ y) (inertiaSize_pos ρ y).ne' (d r)) :
    ∃ g : G, ∃ h : (ρ g).asIso.hom y = y,
      (∀ z, dc (completedPull (ρ g).asIso.hom h z) =
        PowerSeries.rescale (turn (inertiaSize ρ y)) (dc z)) ∧
      ∀ m : ℕ, g ^ m = 1 → inertiaSize ρ y ∣ m := by
  have hpos := inertiaSize_pos ρ y
  have ht := primitive_turn hpos
  let a := rotation (turn (inertiaSize ρ y)) (ht.ne_zero hpos.ne')
  have ha (r) : a (dc (stalkPull f y r)) = dc (stalkPull f y r) := by
    rw [hp]
    exact rescale_expand hpos ht.pow_eq_one _
  obtain ⟨g, ⟨hg, hr⟩, _⟩ := disc_deck π f hdim ρ hf he y dc hdc a ha
  exact ⟨g, hg, hr, fun m hm => ht.dvd_of_pow_eq_one m
    (period_of_rotation y ρ dc g hg _ hr m hm)⟩

end Liu1912.CurveScheme
