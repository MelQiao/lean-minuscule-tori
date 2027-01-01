module

public import CurvePointChart
public import CurveGenericPoint

/-! From one quadratic generic point to its actual centre on the covering
curve, with precisely the specified expansion on all rational functions. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveGlobal Curve Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (f : Y ⟶ X) [Smooth (f ≫ π)]
    [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    (hdim : topologicalKrullDim X = 1) {G : Type} [Group G] [Finite G]
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (he : EtaleOrbit f ρ)
    (x : X) (hx : IsClosed {x}) (d : completedAt x ≃+* O)
    (hd : ComplexDisc π x d)
    (b : Y.functionField →+* L)
    (h : ∀ z, b (genericPull f z) = baseChange (expansion d z))
    (s : G) (hn : s ≠ 1)
    (hb : ∀ z, b (genericPull (ρ s).asIso.hom z) = twist (b z))

include hdim hf he hx hd h hn hb in
set_option maxHeartbeats 1600000 in
theorem specialize_point :
    ∃ y : Y, f y = x ∧ (∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s) ∧
      ∃ dc : completedAt y ≃+* O, ComplexDisc (f ≫ π) y dc ∧ expansion dc = b := by
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let a : U := ⟨x, hu⟩
  let hV := hU.preimage f
  let hv := stable_preimage ρ f hf U
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ hv
  let _ := fieldAction ρ
  have : Nonempty U := ⟨a⟩
  have := nonempty_preimage f U
  have : Algebra.FiniteType ℂ Γ(Y, f ⁻¹ᵁ U) := finiteType_sections (f ≫ π) hV
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  have hnX := smooth_normal π hdim.le
  have := dedekind_sections hU hdim.le hnX
  have := dedekind_above f hU hdim.le (smooth_normal_above π f hdim.le)
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
  have hg : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) :=
    galois_sections ρ f hf hU hnX (galois_of_open π f hdim ρ hf he)
  have := hg.commutes
  let p := (hU.primeIdealOf a).asIdeal
  obtain ⟨hm, hp⟩ := closed_prime hU a hx (by rw [hdim]; exact zero_lt_one)
  let D := (sectionToStalk hU a).trans d
  let B := b.comp (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField)
  have hB (z : Γ(X, U)) :
      B (algebraMap Γ(X, U) Γ(Y, f ⁻¹ᵁ U) z) = baseChange (chartMap p D z : L) := by
    have e := genericPull_apply f (U := U) (V := f ⁻¹ᵁ U) le_rfl z
    rw [Scheme.Hom.appLE_eq_app] at e
    have e' := h (algebraMap Γ(X, U) X.functionField z)
    rw [e, expansion_section hU a d] at e'
    exact e'
  have hs (z : Γ(Y, f ⁻¹ᵁ U)) : B (s⁻¹ • z) = twist (B z) := by
    change b (algebraMap Γ(Y, f ⁻¹ᵁ U) Y.functionField (s⁻¹ • z)) = _
    rw [deck_generic ρ hv]
    change b (genericPull (ρ s⁻¹).asIso.inv _) = _
    rw [map_inv]
    exact hb _
  obtain ⟨c, H, e, he', hφ, _⟩ :=
    point_chart p hp D ((chart_iff π hU a d).mpr hd) B hB s hn hs
  obtain ⟨⟨y, hy⟩, rfl⟩ := (fibreEquiv f hU a).surjective c
  let z : f ⁻¹ᵁ U := ⟨y, show f y ∈ U from hy.symm ▸ hu⟩
  have : (hV.primeIdealOf z).asIdeal.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal
    (fibreEquiv f hU a ⟨y, hy⟩).val p
  let w := sectionToStalk hV z
  let dc : completedAt y ≃+* O := w.symm.trans e
  refine ⟨y, hy, fun g => ?_, dc, ?_, ?_⟩
  · have e : g • fibreEquiv f hU a ⟨y, hy⟩ = fibreEquiv f hU a ⟨y, hy⟩ ↔
        (ρ g).asIso.hom y = y :=
      Subtype.ext_iff.trans (deck_stabilizer ρ hv hV g z)
    exact e.symm.trans (H g)
  · apply (chart_iff (f ≫ π) hV z dc).mp
    intro α
    change e (w.symm (w _)) = _
    rw [RingEquiv.symm_apply_apply]
    exact he' α
  · have := functionField_isFractionRing_of_isAffineOpen Y _ hV
    apply IsFractionRing.ringHom_ext (A := Γ(Y, f ⁻¹ᵁ U))
    intro r
    rw [expansion_section hV z dc]
    change (e (w.symm (w (algebraMap Γ(Y, f ⁻¹ᵁ U) _ r))) : L) = _
    rw [RingEquiv.symm_apply_apply]
    exact hφ r

end Liu1912.CurveScheme
