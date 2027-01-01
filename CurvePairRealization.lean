module

public import CurveFormalValues
public import CurveMarkedModel
public import CurveRootComparison

/-! A single comparison on the specified smooth model. The linear
root is evaluated in an actual Cartan tensor at the chosen point.
Its germ is a local parameter and differs from *each* square root
of the prescribed base coordinate by a unique even unit. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory CurveScheme CurveSpec Quadratic TensorProduct

set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
open CurveScheme.FixedBase

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {D : Data O d} {A : Deck D (σ.comp (diagram η)) (fun g => deck (diagram η g))}
    [AlgebraicGeometry.IsFinite d] (cov : ∀ x : X, ∃ i, x ∈ O i) {U : X.Opens}
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

variable [Fintype R] [Module.Finite ℂ M] [Finite Δ] [Finite (GroupOf η)]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth π]
    [IsProper π] [X.IsSeparated] [ConnectedSpace X]
    [AlgebraicGeometry.Surjective d] [Etale d]
    [AlgebraicGeometry.IsFinite (D.p cov U)] [Etale (D.p cov U)] [Nonempty (D.V cov U)]
    [TopologicalSpace.NoetherianSpace (D.V cov U)] [AlgebraicGeometry.IsFinite (D.proj cov)]
    (hdim : topologicalKrullDim X = 1)
    {C : Coordinates η π deck A} (K : Centers C U) {Y : Scheme.{0}}
    {i : D.V cov U ⟶ Y} {f : Y ⟶ X}
    {r : ℕ} {simple : Fin r → GroupOf η}
    (S : letI := indices η; Roots R simple)
    {n : ℕ} [NeZero n] {m : ℤ} (T : Table n r m) [MulAction (GroupOf η) (Fin n)]
    [MulAction.IsPretransitive (GroupOf η) (Fin n)]

theorem Centers.realization
    (H : letI := indices η
         letI := action (symmetries η)
         OnModel π (D.p cov U) (A.τ cov U) ((K.family cov tor).family.atlas hdim tor)
           (A.auxiliary cov U tor) S T hdim f i) :
    letI := indices η
    letI := action (symmetries η)
    ∃ (ρ : GroupOf η →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
      (sq : i ≫ f = D.q cov U) (_ : IsOpenImmersion i) (_ : AlgebraicGeometry.IsFinite f)
      (_ : AlgebraicGeometry.Surjective f) (_ : AlgebraicGeometry.IsIntegral Y)
      (aux : Y ⟶ Z) (j : Y ⟶ D.total cov) (b : j ≫ D.proj cov = f),
      i ≫ j = D.inclusion cov U ∧ j ≫ D.aux cov = aux ∧ aux ≫ d = f ∧
      (∀ g, (ρ g).asIso.hom ≫ j = j ≫ (A.action cov g).asIso.hom) ∧
      (∀ y (w : completedAt y ≃+* Quadratic.O) (k : CurveSpec.space L ⟶ D.V cov U),
        k ≫ i = puncturedDisc w → ∀ a : CurveSpec.space Quadratic.O ⟶ D.total cov,
        Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ)) ≫ a =
          k ≫ D.inclusion cov U ↔ a = formalDisc w ≫ j) ∧
      ∀ x : X, ∀ hx : IsClosed {x},
      (∃ y : Y, f y = x) ∧ (∃ t : completedAt x, Irreducible t) ∧
      (∀ t : completedAt x, Irreducible t →
        ForParameter π f ρ hf (D.p cov U) i (A.τ cov U) T simple x t ∧
        AllSheets π f ρ hf (D.p cov U) i (A.τ cov U) d aux (D.toZ cov U) σ deck T simple x t) ∧
      ∀ (y : Y) (hy : f y = x),
      letI := (stalkConstants (f ≫ π) y).toAlgebra
      let k := K.idx x hx
      let hm : j y ∈ D.proj cov ⁻¹ᵁ k.S := by
        change D.proj cov (j y) ∈ k.S
        rw [← Scheme.Hom.comp_apply, b, hy]
        exact K.mem x hx
      let hz : (j ≫ D.aux cov) y ∈ d ⁻¹ᵁ k.S := by
        change d ((j ≫ D.aux cov) y) ∈ k.S
        rw [← Scheme.Hom.comp_apply, Category.assoc, D.aux_base, b, hy]
        exact K.mem x hx
      ∃! a : N ⊗[ℂ] (Y.presheaf.stalk y),
        Reads i f sq ((K.pair cov tor x hx).toFrame hdim tor) (cartanPoint P _ a).toRingHom ∧
        (∀ l : weylRing P, cartanPoint P _ a l.val = pointPull (j ≫ D.aux cov) rfl
          (Z.presheaf.germ _ _ hz (C.h k l))) ∧
        (∀ l : Functions M, cartanPoint P _ a l = pointPull j rfl
          ((D.total cov).presheaf.germ _ _ hm (D.coord cov k (C.t k l)))) ∧
        (x ∉ U → ∃ α : R, S.s α ≠ 1 ∧ ExactInertia ρ y (S.s α) ∧
          let r := cartanForm P _ a (P.root α)
          Ideal.span {r} = IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ∧
          ∀ t : completedAt x, Irreducible t →
            (∃ u, completedPull f hy t = u ^ 2) ∧
            ∀ u, completedPull f hy t = u ^ 2 →
              ∃! c, IsUnit c ∧ algebraMap _ (completedAt y) r = u * completedPull f hy c) := by
  let _ := indices η
  let _ := action (symmetries η)
  obtain ⟨ρ, hf, sq, oi, fi, su, yi, hi, sm, _, _, _, _, _, _, move, _, reg,
    _, _, _, _, _, _, _, _, aux, ep, af, _, points⟩ := H
  obtain ⟨j, ⟨e, b, eq, act⟩, _⟩ := A.extend_pairs cov U π hdim f i hi sq ρ hf move aux ep af
  refine ⟨ρ, hf, sq, oi, fi, su, yi, aux, j, b, e, eq, af, act, ?_, ?_⟩
  · intro y w k hk
    exact Data.unique_specialization cov U i w j e k hk
  intro x hx
  obtain ⟨ys, ⟨t₀, ht₀⟩, _, all, branch⟩ := points x hx
  refine ⟨ys, ⟨t₀, ht₀⟩, fun t ht => ⟨(all t ht).1, (all t ht).2.2⟩, fun y hy => ?_⟩
  let _ := (stalkConstants (f ≫ π) y).toAlgebra
  have : Etale (D.q cov U) := inferInstanceAs (Etale (D.p cov U ≫ U.ι))
  obtain ⟨a, ⟨read, weyl, total⟩, un⟩ := K.values cov tor hdim hi sq e b hx hy
  refine ⟨a, ⟨read, weyl, total, ?_⟩, fun a' h => un a' ⟨h.1, h.2.1, h.2.2.1⟩⟩
  intro hU
  have br := ((branch hU).1 y hy).1
  obtain ⟨v, ⟨rv, α, hn, ex, irr, rel⟩, _⟩ := br.read_root hx hy
  have root : v (linearRoot P α) = cartanForm P _ a (P.root α) := by
    rw [Reads.unique rv read]
    exact eval_form P _ _ _
  rw [root] at irr rel
  obtain ⟨_, _, dc, _⟩ := br.square_chart π hdim hf reg hx hy t₀ ht₀
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  exact ⟨α, hn, ex, (stalk_parameter_iff dc _).mpr irr, fun t ht =>
    ⟨(br.square_chart π hdim hf reg hx hy t ht).1, rel t ht⟩⟩

end Liu1912.Cartan.Based.PairGlue

