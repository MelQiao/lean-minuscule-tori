module

public import CurveSchemeFibre
public import CurveParameter

/-! Pullback of a prescribed uniformizer in the completed geometric local ring. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory
open scoped Pointwise

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  {U : X.Opens} (hU : IsAffineOpen U)
  (hdim : topologicalKrullDim X = 1)
  (hnX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
  (hnY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  (y : Y) (hy : f y ∈ U) (hx : IsClosed {f y})
  (G : Type) [Group G] [Finite G] [MulSemiringAction G Γ(Y, f ⁻¹ᵁ U)]

include π hU hdim hnX in
/-- A complex disc at the actual stalk, with its constants induced by π. -/
theorem stalk_disc (x : U) (h : IsClosed {(x : X)}) :
    ∃ d : completedAt (x : X) ≃+* PowerSeries ℂ, ∀ z : ℂ,
      d (algebraMap (X.presheaf.stalk x) _
        (X.presheaf.germ U x x.2 (constants π U z))) = PowerSeries.C z := by
  have : Nonempty U := ⟨x⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := dedekind_sections hU hdim.le hnX
  let _ := (constants π U).toAlgebra
  have : Algebra.FiniteType ℂ Γ(X, U) := finiteType_sections π hU
  obtain ⟨hm, hp⟩ := closed_prime hU x h (by rw [hdim]; exact zero_lt_one)
  obtain ⟨d, hd⟩ := CurveDisc.exists_disc _ hp
  refine ⟨(sectionToStalk hU x).symm.trans d, fun z => ?_⟩
  rw [RingEquiv.trans_apply, ← sectionToStalk_apply hU x, RingEquiv.symm_apply_apply]
  exact hd z

include π hdim hnX hnY hx in
theorem stalk_parameters
    (hG : letI := (f.app U).hom.toAlgebra
          IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U))
    (t : completedAt (f y)) (ht : Irreducible t) :
    let q := ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal
    ((∀ g : G, g • q = q → g = 1) → Irreducible (stalkPull f y t)) ∧
      ∀ s : G, s ≠ 1 → (∀ g : G, g • q = q ↔ g = 1 ∨ g = s) →
      ∃ u : completedAt y, Irreducible u ∧ stalkPull f y t = u ^ 2 ∧
        ∀ w : completedAt y, stalkPull f y t = w ^ 2 → w = u ∨ w = -u := by
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Algebra.FiniteType ℂ Γ(X, U) := finiteType_sections π hU
  have : Algebra.FiniteType ℂ Γ(Y, f ⁻¹ᵁ U) := finiteType_sections (f ≫ π) (hU.preimage f)
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  have := dedekind_sections hU hdim.le hnX
  have := dedekind_above f hU hdim.le hnY
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
  have : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := hG
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  obtain ⟨hm, hp⟩ := closed_prime hU ⟨f y, hy⟩ hx (by rw [hdim]; exact zero_lt_one)
  let c : p.primesOver Γ(Y, f ⁻¹ᵁ U) := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
  have hm' : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  have : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal := hm'
  let a := sectionToStalk hU ⟨f y, hy⟩
  let b := sectionToStalk (hU.preimage f) ⟨y, hy⟩
  have eq : stalkPull f y t = b (FormalMap.pull (algebraMap Γ(X, U) Γ(Y, f ⁻¹ᵁ U))
      (Curve.under_le p c) (a.symm t)) := by
    have z := DFunLike.congr_fun (pull_square f hU (hU.preimage f) y hy) (a.symm t)
    change stalkPull f y (a (a.symm t)) = _ at z
    rw [RingEquiv.apply_symm_apply] at z
    exact z
  rw [eq]
  constructor
  · intro h
    have h' (g : G) (e : g • c = c) : g = 1 := h g (congrArg Subtype.val e)
    exact (Curve.unramified_parameter p hp c G h' (a.symm t) (ht.map a.symm)).map b
  · intro s hs h
    have h' (g : G) : g • c = c ↔ g = 1 ∨ g = s := Subtype.ext_iff.trans (h g)
    obtain ⟨u, hu, he, _, uni⟩ := Curve.square_parameter p hp c G s h' hs (a.symm t) (ht.map a.symm)
    refine ⟨b u, hu.map b, (congrArg b he).trans (map_pow b u 2), ?_⟩
    intro w hw
    obtain ⟨z, rfl⟩ := b.surjective w
    rcases uni z (b.injective (hw.trans (map_pow b z 2).symm)) with e | e
    · exact Or.inl (congrArg b e)
    · exact Or.inr ((congrArg b e).trans (map_neg b u))

end Liu1912.CurveScheme
