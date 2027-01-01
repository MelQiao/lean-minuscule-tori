module

public import CurveQuotientMove
public import CurveProjection
public import CurveCover

/-! At every label the completed pullback is injective. If the point
and label have trivial common stabilizer then the map is an isomorphism.
The target of the pullback is the actual completed stalk of Y. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite G] [Finite I] [AlgebraicGeometry.IsFinite f]

open CurveSpec
variable {U : X.Opens} (hU : IsAffineOpen U) (y : Y) (hy : f y ∈ U) (hx : IsClosed {f y})

set_option maxHeartbeats 800000 in
theorem projection_square (j : I) :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let c := CurveScheme.fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    letI : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨f y, hy⟩ hx
    letI : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
    letI : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
      Ideal.IsMaximal.of_liesOver_isMaximal c.val p
    let q := image G p (c, j)
    let P := FormalMap.pull (projection G j).toRingHom (p := q.val) (q := c.val) le_rfl
    ∃ v : completedAt (label ρ f hf j y) ≃+* discAt q,
      ∀ r, stalkPull (label ρ f hf j) y r =
        sectionToStalk (hU.preimage f) ⟨y, hy⟩ (P (v r)) := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let x : U := ⟨f y, hy⟩
  let p := (hU.primeIdealOf x).asIdeal
  let c := CurveScheme.fibreEquiv f hU x ⟨y, rfl⟩
  have : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed x hx
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
  let q := image G p (c, j)
  let m := localLabel ρ f hf U j
  let i : space D ⟶ quotient ρ f hf I := chart ρ f hf I ⟨U, hU⟩
  have : IsOpenImmersion i := chart_open ρ f hf I ⟨U, hU⟩
  let y' : f ⁻¹ᵁ U := ⟨y, hy⟩
  have hq : m y' = point q.val := rfl
  have he : i (point q.val) = label ρ f hf j y := (label_local ρ f hf ⟨U, hU⟩ y' j).symm
  let v := (openPull i he).trans (completedOver p q).symm
  refine ⟨v, fun r => ?_⟩
  have h : ((f ⁻¹ᵁ U).ι ≫ label ρ f hf j) y' = label ρ f hf j y := rfl
  have e := (pull_comp i m _ (ι_label ρ f hf ⟨U, hU⟩ j).symm he hq h).trans
    (pull_comp (label ρ f hf j) (f ⁻¹ᵁ U).ι _ rfl (rfl : label ρ f hf j y = _)
      (show (f ⁻¹ᵁ U).ι y' = y from rfl) h).symm
  have e' : completedPull i he r = completedOver p q (v r) :=
    ((completedOver p q).apply_symm_apply (openPull i he r)).symm
  have e'' := congrArg (toAmbient y') (DFunLike.congr_fun e r)
  rw [RingHom.comp_apply, RingHom.comp_apply, toAmbient_pull, completedPull_rfl, e'] at e''
  exact e''.symm.trans (DFunLike.congr_fun
    (chart_square G p (hU.preimage f) y' (comap_point f hU (hU.preimage f) y hy) j) (v r))


variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [AlgebraicGeometry.Surjective f] (π : X ⟶ Spec (.of ℂ)) [Smooth π]
  (hdim : topologicalKrullDim X = 1) (he : EtaleOrbit f ρ)

include hf π hdim he in
theorem same_fibre (y z : Y) (hz : f z = f y) : ∃ g, (ρ g).asIso.hom z = y := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
  have hz' : f z ∈ U := hz.symm ▸ hy
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have hg : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) :=
    galois_sections ρ f hf hU (smooth_normal π hdim.le) (galois_of_open π f hdim ρ hf he)
  have := hg.commutes
  let x : U := ⟨f y, hy⟩
  let e := CurveScheme.fibreEquiv f hU x
  obtain ⟨g, h⟩ := MulAction.exists_smul_eq G (e ⟨z, hz⟩) (e ⟨y, rfl⟩)
  let a : {w : Y // f w = x.val} := ⟨(ρ g).asIso.hom z, by rw [← Scheme.Hom.comp_apply, hf]; exact hz⟩
  have h' : g • e ⟨z, hz⟩ = e a :=
    Subtype.ext (deck_prime ρ (stable_preimage ρ f hf U) (hU.preimage f) g ⟨z, hz'⟩)
  exact ⟨g, congrArg Subtype.val (e.injective (h'.symm.trans h))⟩

include π hdim he in
theorem fixed_labels (y : Y) (w : quotient ρ f hf I) (hw : toBase ρ f hf I w = f y) :
    ∃ j : I, label ρ f hf j y = w := by
  obtain ⟨z, i, hz, hi⟩ := exists_label ρ f hf w
  obtain ⟨g, hg⟩ := same_fibre ρ f hf π hdim he y z (hz.trans hw)
  exact ⟨g • i, ((label_eq ρ f hf y z _ i).mpr ⟨g, hg, rfl⟩).trans hi⟩


include π hdim he in
theorem onto_points : Function.Surjective (atLabel ρ f hf y (I := I)) := by
  intro z
  obtain ⟨j, hj⟩ := fixed_labels ρ f hf π hdim he y z.val z.property
  exact ⟨j, Subtype.ext hj⟩

variable [Smooth (f ≫ π)] [MulAction.IsPretransitive G I]

include π hdim he hx in
set_option maxHeartbeats 1000000 in
theorem projection_at (j : I) :
    Function.Injective (stalkPull (label ρ f hf j) y) ∧
    ((∀ g : G, (ρ g).asIso.hom y = y → g • j = j → g = 1) →
      Function.Surjective (stalkPull (label ρ f hf j) y)) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Algebra.FiniteType ℂ Γ(X, U) := finiteType_sections π hU
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  have hn := smooth_normal π hdim.le
  have := dedekind_sections hU hdim.le hn
  have := dedekind_above f hU hdim.le (smooth_normal_above π f hdim.le)
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
  have hg : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) :=
    galois_sections ρ f hf hU hn (galois_of_open π f hdim ρ hf he)
  have := hg.commutes
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  obtain ⟨hm, hp⟩ := closed_prime hU ⟨f y, hy⟩ hx (by rw [hdim]; exact zero_lt_one)
  let c := CurveScheme.fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
  have : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let a := sectionToStalk (hU.preimage f) ⟨y, hy⟩
  have stab (g : G) : g • c = c ↔ (ρ g).asIso.hom y = y :=
    Subtype.ext_iff.trans (deck_stabilizer ρ (stable_preimage ρ f hf U)
      (hU.preimage f) g ⟨y, hy⟩)
  obtain ⟨v, eq⟩ := projection_square ρ f hf hU y hy hx j
  obtain ⟨inj, surj⟩ := completed_projection G p hp c j
  constructor
  · intro r t e
    rw [eq, eq] at e
    exact v.injective (inj (a.injective e))
  · intro hs b
    obtain ⟨t, ht⟩ := surj (fun g h => hs g ((stab g).mp h)) (a.symm b)
    refine ⟨v.symm t, ?_⟩
    rw [eq, RingEquiv.apply_symm_apply, ht]
    exact a.apply_symm_apply b


end Liu1912.CurveQuotient
