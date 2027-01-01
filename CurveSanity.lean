module

public import CurveSupport

/-! A global surjection does not imply that the labels at one particular
upper point exhaust the fibre. Also test the side of the action in (19.11). -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveSanity
open scoped Pointwise
open AlgebraicGeometry CategoryTheory CurveSpec CurveQuotient

theorem global_label_does_not_imply_onto_at_one_point :
    let f := base ℂ (ℂ × ℂ)
    letI : AlgebraicGeometry.IsFinite f := base_finite
    let ρ : Unit →* Aut (space (ℂ × ℂ)) := 1
    ∃ (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (y : space (ℂ × ℂ)),
      AlgebraicGeometry.Surjective (label ρ f hf ()) ∧
      ¬ Function.Surjective (atLabel ρ f hf (I := Unit) y) := by
  intro f ρ
  have : AlgebraicGeometry.IsFinite f := base_finite
  have hf : ∀ g, (ρ g).asIso.hom ≫ f = f := fun _ => Category.id_comp f
  have := RingHom.ker_isPrime (RingHom.fst ℂ ℂ)
  have := RingHom.ker_isPrime (RingHom.snd ℂ ℂ)
  let y := point (RingHom.ker (RingHom.fst ℂ ℂ))
  let z := point (RingHom.ker (RingHom.snd ℂ ℂ))
  refine ⟨hf, y, label_surjective ρ f hf (), ?_⟩
  intro h
  have hz : f z = f y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  obtain ⟨g, hg⟩ := (label_onto_iff ρ f hf (I := Unit) y).mp h z hz
  have hzy : z = y := hg
  have eq : RingHom.ker (RingHom.snd ℂ ℂ) = RingHom.ker (RingHom.fst ℂ ℂ) :=
    congrArg PrimeSpectrum.asIdeal hzy
  have hm : ((1, 0) : ℂ × ℂ) ∈ RingHom.ker (RingHom.snd ℂ ℂ) := rfl
  rw [eq] at hm
  exact one_ne_zero (show (1 : ℂ) = 0 from hm)

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite I]

section
variable [IsAffineHom f] (y : Y)

theorem wrong_inverse (g : G)
    (hfree : ∀ k : G, (ρ k).asIso.hom y = y → k = 1) (j : I) (hj : g⁻¹ • j ≠ g • j) :
    label ρ f hf (g⁻¹ • j) ((ρ g).asIso.hom y) ≠ label ρ f hf j y := by
  intro e
  have hi := (label_eq ρ f hf y y (g⁻¹ • (g⁻¹ • j)) j).mp (by
    have e' := (label_eq ρ f hf ((ρ g).asIso.hom y) y (g⁻¹ • j) (g⁻¹ • (g⁻¹ • j))).mpr
      ⟨g, rfl, smul_inv_smul g _⟩
    exact e'.symm.trans e)
  obtain ⟨k, hk, he⟩ := hi
  rw [hfree k hk, one_smul] at he
  exact hj (by simpa using congrArg (g • ·) he.symm)
end

end Liu1912.CurveSanity
