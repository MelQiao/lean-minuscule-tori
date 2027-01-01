module

public import CurveGlobalField
public import CurveGlobalSplit

/-! Liu v3, Construction 19.3 and Proposition 19.13, Step 2. The algebra
of the actual generic quotient, tensored with the local field at the base,
has the formal-fibre projections and the normalized orders computed on a chart.
The choice of affine open does not enter the Laurent expansion on either curve. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveTensor
open Curve Fibre.Affine Quadratic LocalFactors
open scoped TensorProduct Pointwise

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (y : Y) {U : X.Opens} (hU : IsAffineOpen U) (hy : f y ∈ U)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {b : Branch T} {s : G} {hs : ∀ i, s • i = b.s i}

local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))
local notation "iU" => (chart ρ f hf (Fin n) (Subtype.mk U hU))
local notation "EK" => (K ⊗[(Scheme.functionField X)] (Scheme.functionField Z))
local notation "EL" => (L ⊗[(Scheme.functionField X)] (Scheme.functionField Z))

set_option maxHeartbeats 1500000 in
theorem ramified (H : RamifiedOn π f ρ hf y b s d dc hs) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI : Nonempty U := ⟨⟨f y, hy⟩⟩
    letI := nonempty_preimage f U
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := (genericPull l).toAlgebra
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    letI := (constants π U).toAlgebra
    letI := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
    letI := (f.app U).hom.toAlgebra
    letI : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let c := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    ∃ (_ : p.IsMaximal) (_ : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal)
      (_ : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U)) (ha : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s),
    letI := quadraticScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
    letI := quadratic_tower hU ⟨f y, hy⟩ d
    let hi : iU ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec :=
      chart_toBase ρ f hf (Fin n) ⟨U, hU⟩
    (expansion dc).comp (genericPull f) = (algebraMap K L).comp (algebraMap X.functionField K) ∧
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra K R), Nonempty (Weil R EK)) ∧
    ∃ (M : Model p K D) (σ : Fin n → (∀ z, M.F z) →ₐ[K] L),
      let e := modelEquiv iU l hU hi M
      let u := Units.mapEquiv e.toMulEquiv
      (∀ a z, e (1 ⊗ₜ[X.functionField] chartPull iU a) z =
        algebraMap (discAt z) (M.F z) (algebraMap D (discAt z) a)) ∧
      (∀ (j : Fin n) (t : K) (w : (Z).functionField),
        letI := label_surjective ρ f hf j
        σ j (e (t ⊗ₜ[X.functionField] w)) =
          algebraMap K L t * expansion dc (genericPull (label ρ f hf j) w)) ∧
      (∀ j a, σ j (M.regular a) = onFormalFibre G p c
        ((sectionToStalk (hU.preimage f) ⟨y, hy⟩).trans dc) j a) ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (W : Weil R EK), ∃ S : Source b R,
        (∀ j, S.split (mon _ (FreeAbelianGroup.of j)) =
          (W.coordinate ((σ j).comp e.toAlgHom)).val) ∧
        (∀ (q : R →ₐ[K] K) j, (S.tuple q j).toMul.val = σ j (e (W.points q).val)) ∧
        (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
          (if b.s j = j then 2 else 1) *
          (M.v (image G p (c, j))).val (component (u (W.points q)) (image G p (c, j)))) ∧
        (∀ (q : R →ₐ[K] K) j, ord (S.tuple q j) =
          b.pullOrder (divisorOn M.v (labels G p c b s ha hs) (u (W.points q))) j) ∧
        Function.Surjective (fun q => divisorOn M.v (labels G p c b s ha hs) (u (W.points q))) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := nonempty_preimage f U
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  let _ := (genericPull l).toAlgebra
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  let c := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
  obtain ⟨hm, hm', hg, ha, H'⟩ := H U hU hy
  let _ := quadraticScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
  have := quadratic_tower hU ⟨f y, hy⟩ d
  have hi : iU ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec := chart_toBase ρ f hf (Fin n) ⟨U, hU⟩
  obtain ⟨⟨R₀, _, _, ⟨W₀⟩⟩, M, σ, hσ, hreg, hW⟩ := H'
  let r := chartEquiv iU l hU hi K
  let e := modelEquiv iU l hU hi M
  have hsheet (j : Fin n) :
      letI := label_surjective ρ f hf j
      ∀ t w, σ j (e (t ⊗ₜ[X.functionField] w)) =
        algebraMap K L t * expansion dc (genericPull (label ρ f hf j) w) := by
    have := label_surjective ρ f hf j
    exact model_sheet l (label ρ f hf j) dc hU (hU.preimage f) hy iU hi (projection G j).toRingHom
      M (σ j) (label_pull ρ f hf ⟨U, hU⟩ j) (hσ j)
  have := label_surjective ρ f hf (0 : Fin n)
  refine ⟨hm, hm', hg, ha, base_compatibility l (label ρ f hf (0 : Fin n)) dc f
    (label_toBase ρ f hf _) ((σ 0).comp e.toAlgHom) (hsheet 0),
    ⟨R₀, inferInstance, inferInstance, ⟨CurveWeil.transport W₀ r⟩⟩, M, σ,
    modelEquiv_chart iU l hU hi M, fun j => hsheet j, hreg, ?_⟩
  intro R _ _ W
  obtain ⟨S, hS, h₁, h₂, h₃⟩ := hW R (CurveWeil.transport W r.symm)
  simp only [CurveWeil.transport_points] at h₁ h₂ h₃
  have std (j : Fin n) : S.split (mon _ (FreeAbelianGroup.of j)) =
      (W.coordinate ((σ j).comp e.toAlgHom)).val := by
    rw [hS, CurveWeil.transport_coordinate]
    rfl
  refine ⟨S, std, ?_, h₁, h₂, h₃⟩
  intro q j
  change Quadratic.extend q (S.split (mon _ (FreeAbelianGroup.of j))) = _
  rw [std, Weil.evaluation]
  rfl

set_option maxHeartbeats 1500000 in
theorem ordinary (H : OrdinaryOn (n := n) π f ρ hf y d dc) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI : Nonempty U := ⟨⟨f y, hy⟩⟩
    letI := nonempty_preimage f U
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := (genericPull l).toAlgebra
    letI := (expansion d).toAlgebra
    letI := (constants π U).toAlgebra
    letI := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
    letI := (f.app U).hom.toAlgebra
    letI : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let c := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    ∃ (_ : p.IsMaximal) (_ : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal),
    letI := splitScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
    letI := split_tower hU ⟨f y, hy⟩ d
    let hi : iU ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec :=
      chart_toBase ρ f hf (Fin n) ⟨U, hU⟩
    (expansion dc).comp (genericPull f) = algebraMap X.functionField L ∧
    ∃ (M : Model p L D) (σ : Fin n → (∀ z, M.F z) →ₐ[L] L),
      let e := modelEquiv iU l hU hi M
      let u := Units.mapEquiv e.toMulEquiv
      (∀ a z, e (1 ⊗ₜ[X.functionField] chartPull iU a) z =
        algebraMap (discAt z) (M.F z) (algebraMap D (discAt z) a)) ∧
      (∀ (j : Fin n) (t : L) (w : (Z).functionField),
        letI := label_surjective ρ f hf j
        σ j (e (t ⊗ₜ[X.functionField] w)) =
          t * expansion dc (genericPull (label ρ f hf j) w)) ∧
      (∀ j a, σ j (M.regular a) = onFormalFibre G p c
        ((sectionToStalk (hU.preimage f) ⟨y, hy⟩).trans dc) j a) ∧
      let P := fun (a : ELˣ) (j : Fin n) =>
        Additive.ofMul (Units.map (σ j).toRingHom.toMonoidHom (u a))
      Function.Bijective P ∧
      (∀ a j, ord (P a j) = (M.v (image G p (c, j))).val
        (component (u a) (image G p (c, j)))) ∧
      letI : CommRing EL := inferInstance
      letI : Algebra L EL := inferInstance
      ∀ (R : Type) [CommRing R] [Algebra L R], Function.Bijective
        (fun (a : (EL ⊗[L] R)ˣ) (j : Fin n) =>
          Units.map (splitProjection (fun k => (σ k).comp e.toAlgHom) R j).toRingHom.toMonoidHom a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := nonempty_preimage f U
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  let _ := (genericPull l).toAlgebra
  let _ := (expansion d).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  let c := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
  obtain ⟨hm, hm', H'⟩ := H U hU hy
  let _ := splitScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
  have := split_tower hU ⟨f y, hy⟩ d
  have hi : iU ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec := chart_toBase ρ f hf (Fin n) ⟨U, hU⟩
  obtain ⟨M, σ, hσ, hreg, hbij, hord⟩ := H'
  let r := chartEquiv iU l hU hi L
  let e := modelEquiv iU l hU hi M
  have hsheet (j : Fin n) :
      letI := label_surjective ρ f hf j
      ∀ t w, σ j (e (t ⊗ₜ[X.functionField] w)) =
        t * expansion dc (genericPull (label ρ f hf j) w) := by
    have := label_surjective ρ f hf j
    exact model_sheet l (label ρ f hf j) dc hU (hU.preimage f) hy iU hi (projection G j).toRingHom
      M (σ j) (label_pull ρ f hf ⟨U, hU⟩ j) (hσ j)
  have := label_surjective ρ f hf (0 : Fin n)
  have hb := hbij.comp (Units.mapEquiv r.symm.toMulEquiv).bijective
  refine ⟨hm, hm', base_compatibility (F := L) l (label ρ f hf (0 : Fin n)) dc f
    (label_toBase ρ f hf _) ((σ 0).comp e.toAlgHom) (hsheet 0),
    M, σ, modelEquiv_chart iU l hU hi M, fun j => hsheet j, hreg, hb, ?_, ?_⟩
  · exact fun a j => hord (Units.mapEquiv r.symm.toMulEquiv a) j
  · exact split_points e (fun j => (σ j).comp e.toAlgHom) hb

end Liu1912.CurveGlobal
