module

public import CurvePairSpace

/-! Affine tests for the morphism with target U. A chart containing
each closed point suffices. The rings on X need no local splitting
of the auxiliary torsor. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

open Scheme

variable {X V : Scheme.{0}} {U : X.Opens} (p : V ⟶ U.toScheme)

set_option backward.isDefEq.respectTransparency false in
theorem affine_test (S : X.Opens) (le : S ≤ U) (ha : IsAffineOpen S)
    (hb : IsAffineOpen ((p ≫ U.ι) ⁻¹ᵁ S))
    (hf : ((p ≫ U.ι).app S).hom.Finite) (he : ((p ≫ U.ι).app S).hom.Etale) :
    AlgebraicGeometry.IsFinite (p ∣_ (U.ι ⁻¹ᵁ S)) ∧ Etale (p ∣_ (U.ι ⁻¹ᵁ S)) := by
  have h₀ : IsAffineOpen (U.ι ⁻¹ᵁ S) := by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, U.ι.image_preimage_eq_opensRange_inf,
      Opens.opensRange_ι, inf_eq_right.mpr le]
    exact ha
  have : IsAffine (U.ι ⁻¹ᵁ S).toScheme := h₀
  have : IsAffine (p ⁻¹ᵁ (U.ι ⁻¹ᵁ S)).toScheme := hb
  have := U.ι.isIso_app S (by rw [Opens.opensRange_ι]; exact le)
  rw [Hom.comp_app, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_left_isIso] at hf
  rw [Hom.comp_app, CommRingCat.hom_comp, RingHom.Etale.respectsIso.cancel_left_isIso] at he
  constructor
  · rw [HasAffineProperty.iff_of_isAffine (P := @AlgebraicGeometry.IsFinite)]
    refine ⟨hb, ?_⟩
    rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
    change (p.app ((U.ι ⁻¹ᵁ S).ι ''ᵁ ⊤)).hom.Finite
    rwa [Opens.ι_image_top]
  · rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
    rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.Etale.respectsIso.cancel_right_isIso]
    change (p.app ((U.ι ⁻¹ᵁ S).ι ''ᵁ ⊤)).hom.Etale
    rwa [Opens.ι_image_top]

variable [JacobsonSpace X] [JacobsonSpace U.toScheme]

set_option backward.isDefEq.respectTransparency false in
theorem affine_cover (charts : ∀ x : X, IsClosed {x} → x ∈ U →
    ∃ S : X.Opens, x ∈ S ∧ S ≤ U ∧ IsAffineOpen S ∧ IsAffineOpen ((p ≫ U.ι) ⁻¹ᵁ S) ∧
      ((p ≫ U.ι).app S).hom.Finite ∧ ((p ≫ U.ι).app S).hom.Etale) :
    AlgebraicGeometry.IsFinite p ∧ Etale p := by
  have local_test (x : U.toScheme) : ∃ W : U.toScheme.Opens, x ∈ W ∧
      AlgebraicGeometry.IsFinite (p ∣_ W) ∧ Etale (p ∣_ W) := by
    obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
      isClosed_closure.isLocallyClosed
    obtain ⟨S, hS, e, h, h', hf, he⟩ :=
      charts (U.ι y) (U.ι.closedPoints_subset_preimage_closedPoints hc) y.property
    exact ⟨U.ι ⁻¹ᵁ S, (specializes_iff_mem_closure.mpr hy).mem_open (U.ι ⁻¹ᵁ S).isOpen hS,
      affine_test p S e h h' hf he⟩
  choose W hw H using local_test
  exact ⟨IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @AlgebraicGeometry.IsFinite) (f := p)
      (fun x => ⟨W x, hw x, (H x).1⟩),
    IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Etale) (f := p)
      (fun x => ⟨W x, hw x, (H x).2⟩)⟩

end Liu1912.Cartan
