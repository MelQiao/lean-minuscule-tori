module

public import CurvePairSpace

/-! Simple transitivity on the geometric closed fibres over the
auxiliary curve. Transitivity comes from invariants, freeness from
the same difference ideals as étaleness. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

open scoped Pointwise

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}
    {x : X} (F : Pair η π base E x)
    [P.IsCrystallographic] [P.IsReduced] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    (e : F.affinePairs)

include B ι e in
set_option backward.isDefEq.respectTransparency false in
theorem Pair.aux_trans [AlgebraicGeometry.IsFinite d₀] (y z : V)
    (hy : q y ∈ F.U) (hz : q z ∈ F.U) (eq : E.map z = E.map y) :
    ∃ w : P.weylGroup, (τ (embed η w)).asIso.hom y = z := by
  let _ := F.weylDeck
  let _ := (E.pull F.U).toAlgebra
  have := F.weyl_scalar
  have := (F.weyl_invariant B ι e).2
  have := Finite.of_injective _ (perm_faithful B ι)
  let hV := e.1
  let hZ := F.affine.preimage d₀
  let a : q ⁻¹ᵁ F.U := ⟨y, hy⟩
  let b : q ⁻¹ᵁ F.U := ⟨z, hz⟩
  have h : Ideal.under Γ(Z, d₀ ⁻¹ᵁ F.U) (hV.primeIdealOf a).asIdeal =
      Ideal.under Γ(Z, d₀ ⁻¹ᵁ F.U) (hV.primeIdealOf b).asIdeal := by
    change (PrimeSpectrum.comap (E.map.appLE _ _ (E.domain F.U).le).hom
      (hV.primeIdealOf a)).asIdeal =
      (PrimeSpectrum.comap (E.map.appLE _ _ (E.domain F.U).le).hom (hV.primeIdealOf b)).asIdeal
    unfold a b
    rw [IsAffineOpen.comap_primeIdealOf_appLE _ hZ _ hV,
      IsAffineOpen.comap_primeIdealOf_appLE _ hZ _ hV]
    exact congrArg (fun c => (hZ.primeIdealOf c).asIdeal) (Subtype.ext eq.symm)
  obtain ⟨w, hw⟩ := Algebra.IsInvariant.exists_smul_of_under_eq Γ(Z, d₀ ⁻¹ᵁ F.U) _
    P.weylGroup _ _ h
  have he := hw.trans (deck_prime (τ.comp (embed η))
    (stable_preimage _ q (fun w => base (embed η w)) F.U) hV w a)
  exact ⟨w, ((hV.fromSpec_primeIdealOf b).symm.trans
    ((congrArg hV.fromSpec (PrimeSpectrum.ext he)).trans (hV.fromSpec_primeIdealOf _))).symm⟩

include B ι e in
set_option backward.isDefEq.respectTransparency false in
theorem Pair.aux_free [LocallyOfFiniteType (q ≫ π)] (y : V) (hy : q y ∈ F.U)
    (hc : IsClosed {y}) (w : P.weylGroup) (hw : (τ (embed η w)).asIso.hom y = y) :
    w = 1 := by
  by_contra hn
  let _ := F.weylDeck
  let _ := (constants (q ≫ π) (q ⁻¹ᵁ F.U)).toAlgebra
  have := finiteType_sections (q ≫ π) e.1
  let a : q ⁻¹ᵁ F.U := ⟨y, hy⟩
  have := e.1.primeIdealOf_isMaximal_of_isClosed a hc
  have h := (deck_stabilizer (τ.comp (embed η))
    (stable_preimage _ q (fun g => base (embed η g)) F.U) e.1 w a).mpr hw
  have he (b) (hb : b ∈ (e.1.primeIdealOf a).asIdeal) :
      w • b ∈ (e.1.primeIdealOf a).asIdeal := by
    have hs := Ideal.smul_mem_pointwise_smul w b _ hb
    rwa [h] at hs
  exact free_closed w _ (deck_constants π q F.U τ base (embed η w⁻¹))
    he (F.disjoint B ι e w hn)

end Liu1912.Cartan.Based
