module

public import CurveRootPair
public import CurveExtendProper
public import Mathlib.RingTheory.Invariant.Basic

/-! On an open trivializing the canonical bundle, let P be the Cartan
coordinate ring with the full deck action. D may be taken to be
FixedPoints.subalgebra ℂ P G. The equivariant section t is required only
on the regular open W, which need not contain the point y. The auxiliary
finite cover Z records the diagram-group torsor, separately from P.
No choice of upper parameter or local inertia generator is an input. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveGlobal CurveScheme Quadratic

section
variable {D P B F : Type} [CommRing D] [CommRing P] [CommRing B] [Field F]
    [Algebra D P] [Algebra B F] [IsFractionRing B F] [IsIntegrallyClosed B]
    [Algebra.IsIntegral D P]
    (h : D →+* B) (τ : P →+* F)
    (he : ∀ a, τ (algebraMap D P a) = algebraMap B F (h a))

include he in
theorem extend_invariants :
    ∃! v : P →+* B, ∀ a, algebraMap B F (v a) = τ a := by
  let _ := h.toAlgebra
  let _ := ((algebraMap B F).comp h).toAlgebra
  have : IsScalarTower D B F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let t : P →ₐ[D] F := ⟨τ, he⟩
  have reg (a : P) : ∃ b : B, algebraMap B F b = τ a := by
    have ht := (Algebra.IsIntegral.isIntegral (R := D) a).map t
    exact IsIntegrallyClosed.isIntegral_iff.mp (ht.tower_top (A := B))
  choose v hv using reg
  have inj := IsFractionRing.injective B F
  let w : P →+* B :=
    { toFun := v
      map_one' := inj (by rw [hv, map_one, map_one])
      map_zero' := inj (by rw [hv, map_zero, map_zero])
      map_mul' := fun a b => inj (by rw [hv, map_mul, map_mul, hv, hv])
      map_add' := fun a b => inj (by rw [hv, map_add, map_add, hv, hv]) }
  exact ⟨w, hv, fun u hu => RingHom.ext fun a => inj ((hu a).trans (hv a).symm)⟩
end

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P]
    [MulSemiringAction G P] [Algebra.IsIntegral D P]
    (y : Y) (hn : IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : D →+* X.presheaf.stalk (f y)) (τ : P →+* Y.functionField)
    (he : ∀ a, τ (algebraMap D P a) = genericPull f
      (algebraMap (X.presheaf.stalk (f y)) X.functionField (h a)))
    (hτ : ∀ (g : G) a, genericPull (ρ g).asIso.hom (τ a) = τ (g⁻¹ • a))

include hn he hτ in
omit [Finite G] in
theorem cartan_stalk :
    ∃ v : P →+* Y.presheaf.stalk y,
      (∀ a, algebraMap (Y.presheaf.stalk y) Y.functionField (v a) = τ a) ∧
      (∀ a, v (algebraMap D P a) = pointPull f rfl (h a)) ∧
      ∀ (g : G) (hg : (ρ g).asIso.hom y = y) a,
        pointPull (ρ g).asIso.hom hg (v a) = v (g⁻¹ • a) := by
  obtain ⟨v, hv, _⟩ := extend_invariants ((pointPull f (y := y) rfl).comp h) τ
    (fun a => (he a).trans (genericPull_point f rfl (h a)))
  have inj := IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  refine ⟨v, hv, fun a => inj ?_, fun g hg a => inj ?_⟩
  · rw [hv, he, genericPull_point f (y := y) rfl]
  · rw [← genericPull_point (ρ g).asIso.hom hg, hv, hv, hτ]

section
variable {U : X.Opens} (hy : f y ∈ U)
    {W : Y.Opens} [Nonempty W] (hw : W ≤ f ⁻¹ᵁ U)
    (stable : ∀ g, W ≤ (ρ g).asIso.hom ⁻¹ᵁ W)
    (hU : D →+* Γ(X, U)) (t : P →+* Γ(Y, W))
    (over : ∀ a, t (algebraMap D P a) = f.appLE U W hw (hU a))
    (move : ∀ (g : G) b, (ρ g).asIso.hom.appLE W W (stable g) (t b) = t (g⁻¹ • b))

include over move in
omit [Finite G] [Algebra.IsIntegral D P] in
theorem cartan_on_open :
    let ξ := (algebraMap Γ(Y, W) Y.functionField).comp t
    let η := (X.presheaf.germ U (f y) hy).hom.comp hU
    (∀ a, ξ (algebraMap D P a) = genericPull f
      (algebraMap (X.presheaf.stalk (f y)) X.functionField (η a))) ∧
    (∀ (g : G) b, genericPull (ρ g).asIso.hom (ξ b) = ξ (g⁻¹ • b)) := by
  have : Nonempty U := ⟨⟨_, hy⟩⟩
  constructor
  · intro a
    change algebraMap Γ(Y, W) Y.functionField (t (algebraMap D P a)) =
      genericPull f (algebraMap (X.presheaf.stalk (f y)) X.functionField
        (X.presheaf.germ U (f y) hy (hU a)))
    rw [over, X.algebraMap_germ_eq_germToFunctionField hy]
    exact (genericPull_apply f hw (hU a)).symm
  · intro g b
    change genericPull (ρ g).asIso.hom (algebraMap Γ(Y, W) Y.functionField (t b)) = _
    rw [genericPull_apply _ (stable g), move]
    rfl
end

variable (π : X ⟶ Spec (.of ℂ)) [Smooth π] [AlgebraicGeometry.IsFinite f]
    [Smooth (f ≫ π)] [IsSeparated (f ≫ π)] (hdim : topologicalKrullDim X = 1)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (orbit : EtaleOrbit f ρ) (hx : IsClosed {f y})
    {R : Type} [Fintype R] [MulAction G R] (α : R → P)
    (ha : ∀ (g : G) b, α (g • b) = g • α b)
    (D₀ : D) (hD : algebraMap D P D₀ = ∏ b, α b)
    (h₁ : Irreducible (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y)) (h D₀)))

include ha in
omit [Finite G] [Algebra.IsIntegral D P] in
theorem invariant_discriminant [Algebra.IsInvariant D P G] : ∃ δ : D, algebraMap D P δ = ∏ b, α b := by
  apply Algebra.IsInvariant.isInvariant (G := G)
  intro g
  rw [Finset.smul_prod']
  simp only [← ha]
  exact Equiv.prod_comp (MulAction.toPerm g) α

include π he hτ hdim hf orbit hx ha hD h₁ in
set_option maxHeartbeats 1200000 in
theorem formal_cartan :
    ∃ (g : G) (v : P →+* O),
      (∃ (a : P →+* Y.presheaf.stalk y) (dc : completedAt y ≃+* O),
        (∀ b, algebraMap (Y.presheaf.stalk y) Y.functionField (a b) = τ b) ∧
        ComplexDisc (f ≫ π) y dc ∧
        ∀ b, v b = dc (algebraMap (Y.presheaf.stalk y) (completedAt y) (a b))) ∧
      (ρ g).asIso.hom y = y ∧
      (∀ m : ℕ, g ^ m = 1 → inertiaSize ρ y ∣ m) ∧
      (∏ b, v (α b)) = PowerSeries.X ^ inertiaSize ρ y ∧
      ∀ b, v (α (g⁻¹ • b)) = PowerSeries.rescale (turn (inertiaSize ρ y)) (v (α b)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨a, hgen, hbase, heq⟩ := cartan_stalk f ρ y (smooth_normal_above π f hdim.le y) h τ he hτ
  obtain ⟨d, hd, ht⟩ := disc_of_parameter π hdim (smooth_normal π hdim.le) (f y) hx _ h₁
  obtain ⟨dc, hdc, hp⟩ := tame_parameter π f hdim ρ hf orbit y hx d hd
  obtain ⟨g, hg, hr, hm⟩ := tame_rotation y ρ dc π f hdim hf orbit hdc d hp
  let j := algebraMap (Y.presheaf.stalk y) (completedAt y)
  let v := dc.toRingHom.comp (j.comp a)
  refine ⟨g, v, ⟨a, dc, hgen, hdc, fun _ => rfl⟩, hg, hm, ?_, fun b => ?_⟩
  · rw [← map_prod, ← hD]
    change dc (j (a (algebraMap D P D₀))) = _
    have hp' := hp (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y)) (h D₀))
    rw [← completedPull_rfl, completedPull, FormalMap.pull_affine, ht, PowerSeries.expand_X] at hp'
    rw [hbase]
    exact hp'
  · change dc (j (a (α (g⁻¹ • b)))) = PowerSeries.rescale _ (dc (j (a (α b))))
    rw [ha, ← heq g hg, ← hr, completedPull, FormalMap.pull_affine]

theorem equations_map {S T : Type} [CommRing S] [CommRing T] {E : Set (R → ℤ)}
    {r : R → S} (hr : equations E r) (v : S →+* T) : equations E (fun b => v (r b)) := by
  intro c hc
  simpa only [map_sum, map_mul, map_intCast, map_zero] using congrArg v (hr c hc)

theorem coeff_mem {E : Set (R → ℤ)} {r : R → O} (hr : equations E r) (k : ℕ) :
    (fun b => PowerSeries.coeff k (r b)) ∈ space E := by
  intro c hc
  have e := congrArg (PowerSeries.coeff k (R := ℂ)) (hr c hc)
  simpa only [map_sum, ← zsmul_eq_mul, map_zsmul, map_zero] using e

section
variable {V Z : Scheme.{0}} [X.IsSeparated] {Δ : Type} [Group Δ]
    (δ : G →* Δ)
    (q : Z ⟶ X) [AlgebraicGeometry.IsFinite q] (σ : Δ →* Aut Z)
    (hq : ∀ d, (σ d).asIso.hom ≫ q = q)
    (free : ∀ z : Z, IsClosed {q z} → ∀ d, (σ d).asIso.hom z = z → d = 1)
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (μ : G →* Aut V) (hiμ : ∀ g, i ≫ (ρ g).asIso.hom = (μ g).asIso.hom ≫ i)
    (p : V ⟶ Z) (hp : p ≫ q = i ≫ f)
    (hμ : ∀ g, (μ g).asIso.hom ≫ p = p ≫ (σ (δ g)).asIso.hom)
    (hdimY : topologicalKrullDim Y ≤ 1)

include π hdim hf hq hi hiμ hp hμ hdimY in
omit [AlgebraicGeometry.Surjective f] [Finite G] [Smooth π] [IsSeparated (f ≫ π)] in
theorem auxiliary_extension :
    ∃! j : Y ⟶ Z, i ≫ j = p ∧ j ≫ q = f ∧
      ∀ g, (ρ g).asIso.hom ≫ j = j ≫ (σ (δ g)).asIso.hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have hv := valuation_ring_stalk hdimY (smooth_normal_above π f hdim.le)
  obtain ⟨j, ⟨hij, hj⟩, uniq⟩ := extend_dense_to_proper f q hv i hi p hp
  have : IsDominant i := ⟨hi⟩
  refine ⟨j, ⟨hij, hj, ?_⟩, fun u hu => uniq u ⟨hu.1, hu.2.1⟩⟩
  intro g
  apply ext_of_isDominant_of_isSeparated q _ i
  · rw [← Category.assoc, hiμ, Category.assoc, hij, hμ, ← Category.assoc, hij]
  · rw [Category.assoc, hj, hf, Category.assoc, hq, hj]

include π hdim hf hx hq free hi hiμ hp hμ hdimY in
omit [AlgebraicGeometry.Surjective f] [Finite G] [Smooth π] [IsSeparated (f ≫ π)] in
theorem auxiliary_kernel (g : G) (hg : (ρ g).asIso.hom y = y) :
    δ g = 1 := by
  obtain ⟨j, ⟨_, hj, he⟩, _⟩ :=
    auxiliary_extension f ρ π hdim hf δ q σ hq i hi μ hiμ p hp hμ hdimY
  apply free (j y) (by rw [← Scheme.Hom.comp_apply, hj]; exact hx)
  rw [← Scheme.Hom.comp_apply, ← he g, Scheme.Hom.comp_apply, hg]
end

variable {l : ℕ} {simple : Fin l → G} (S : Roots R simple)
    (hlin : equations S.relations α)
    (hw : ∀ g, (ρ g).asIso.hom y = y → g ∈ Subgroup.closure (Set.range simple))

include π he hτ hdim hf orbit hx ha hD h₁ hlin hw in
theorem cartan_pair :
    inertiaSize ρ y = 2 ∧ ∃ a, S.s a ≠ 1 ∧ ExactInertia ρ y (S.s a) ∧
      ∃ (w : P →+* Y.presheaf.stalk y) (dc : completedAt y ≃+* O),
        (∀ b, algebraMap (Y.presheaf.stalk y) Y.functionField (w b) = τ b) ∧
        ComplexDisc (f ≫ π) y dc ∧
        let r := fun b => dc (algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α b)))
        S.s a • a ≠ a ∧ r (S.s a • a) = -r a ∧ (r a).order = 1 ∧
          (r (S.s a • a)).order = 1 ∧ ∀ b, b ≠ a → b ≠ S.s a • a → IsUnit (r b) := by
  obtain ⟨g, v, ⟨w, dc, hw', hd', hv⟩, hg, hm, prod, act⟩ :=
    formal_cartan f ρ y h τ he hτ π hdim hf orbit hx α ha D₀ hD h₁
  have period (m : ℕ) (em : g⁻¹ ^ m = 1) : inertiaSize ρ y ∣ m :=
    hm m (by simpa only [inv_pow, inv_eq_one] using em)
  obtain ⟨e, a, eg, hz⟩ := S.simple_zero (inertiaSize_pos ρ y) (fun b => v (α b)) prod
    (coeff_mem (equations_map hlin v)) g⁻¹ (Subgroup.inv_mem _ (hw g hg)) act period
  have ne : g ≠ 1 := by
    intro h'
    have := hm 1 (by rw [pow_one, h'])
    rw [e] at this
    norm_num at this
  have ge : g = S.s a := by rw [← inv_inv g, eg, S.inv]
  let _ := pointAction ρ
  refine ⟨e, a, ge ▸ ne, ge ▸ Curve.small_stabilizer (j := y) ne hg e.le,
    w, dc, hw', hd', ?_⟩
  rw [e] at prod
  simpa only [hv] using S.only_pair (fun b => v (α b)) (coeff_mem (equations_map hlin v)) prod a hz

section
variable {U : X.Opens} (hy : f y ∈ U)
    {W : Y.Opens} [Nonempty W] (hw : W ≤ f ⁻¹ᵁ U)
    (stable : ∀ g, W ≤ (ρ g).asIso.hom ⁻¹ᵁ W)
    (hU : D →+* Γ(X, U)) (t : P →+* Γ(Y, W))
    (over : ∀ a, t (algebraMap D P a) = f.appLE U W hw (hU a))
    (move : ∀ (g : G) b, (ρ g).asIso.hom.appLE W W (stable g) (t b) = t (g⁻¹ • b))

variable {V Z : Scheme.{0}} [X.IsSeparated] {Δ : Type} [Group Δ]
    (δ : G →* Δ)
    (hker : ∀ g, δ g = 1 → g ∈ Subgroup.closure (Set.range simple))
    (q : Z ⟶ X) [AlgebraicGeometry.IsFinite q] (σ : Δ →* Aut Z)
    (hq : ∀ d, (σ d).asIso.hom ≫ q = q)
    (free : ∀ z : Z, IsClosed {q z} → ∀ d, (σ d).asIso.hom z = z → d = 1)
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (μ : G →* Aut V) (hiμ : ∀ g, i ≫ (ρ g).asIso.hom = (μ g).asIso.hom ≫ i)
    (p : V ⟶ Z) (hp : p ≫ q = i ≫ f)
    (hμ : ∀ g, (μ g).asIso.hom ≫ p = p ≫ (σ (δ g)).asIso.hom)
    (hdimY : topologicalKrullDim Y ≤ 1)

variable (hd : Irreducible (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y))
    (X.presheaf.germ U (f y) hy (hU D₀))))

include π hdim hf orbit hx ha hD hlin hker hq free hi hiμ hp hμ hdimY over move hd in
set_option maxHeartbeats 1200000 in
omit [Algebra.IsIntegral D P] in
theorem square_from_open [Algebra.IsInvariant D P G] :
    inertiaSize ρ y = 2 ∧ ∃ a, Table.IsReflection simple (S.s a) ∧
      ∃ hs : ExactInertia ρ y (S.s a), ∀ t₀ : completedAt (f y), Irreducible t₀ →
      ∃ u : completedAt y, Irreducible u ∧ stalkPull f y t₀ = u ^ 2 ∧
        completedPull (ρ (S.s a)).asIso.hom ((hs _).mpr (.inr rfl)) u = -u ∧
        ∀ w : completedAt y, stalkPull f y t₀ = w ^ 2 → w = u ∨ w = -u := by
  have := Algebra.IsInvariant.isIntegral D P G
  have hW (g) (hg : (ρ g).asIso.hom y = y) := hker g
    (auxiliary_kernel f ρ y π hdim hf hx δ q σ hq free i hi μ hiμ p hp hμ hdimY g hg)
  obtain ⟨H, J⟩ := cartan_on_open f ρ y hy hw stable hU t over move
  obtain ⟨e, a, hn, hs, _⟩ := cartan_pair f ρ y
    ((X.presheaf.germ U (f y) hy).hom.comp hU)
    ((algebraMap Γ(Y, W) Y.functionField).comp t) H J π hdim hf orbit hx α ha D₀ hD hd S hlin hW
  refine ⟨e, a, S.reflection a, hs, fun t₀ ht => ?_⟩
  obtain ⟨_, _, _, _, lift⟩ := geometric_parameters π f hdim ρ hf orbit y hx t₀ ht
  obtain ⟨_, u, _, hu, _, hsq, hneg, hun⟩ := lift (S.s a) hn hs
  exact ⟨u, hu, hsq, hneg, hun⟩
end

end Liu1912.Cartan
