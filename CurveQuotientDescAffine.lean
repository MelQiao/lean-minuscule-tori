module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Gluing

/-! Descent for a finite family of closed maps between affine schemes.
We extend joint injectivity of pullbacks on global sections to all opens
and lift invariant pullbacks on principal opens. No reducedness is needed. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient.Descent
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

variable {X Y Z : Scheme.{0}} {I : Type}

/-- A jointly surjective family whose pullbacks detect sections detects
morphisms to any scheme, including nonseparated schemes. -/
theorem hom_ext {D : I → Scheme.{0}} (π : ∀ i, D i ⟶ X)
    (hs : ∀ x : X, ∃ i y, π i y = x)
    (hi : ∀ (U : X.Opens) (a b : Γ(X, U)), (∀ i, (π i).app U a = (π i).app U b) → a = b)
    {u v : X ⟶ Z} (e : ∀ i, π i ≫ u = π i ≫ v) : u = v := by
  have he : u.base = v.base := by
    ext x
    obtain ⟨i, y, rfl⟩ := hs x
    exact congrArg (fun t : D i ⟶ Z => t y) (e i)
  refine Scheme.Hom.ext he fun U => ?_
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply hi
  intro i
  have h := Scheme.Hom.congr_app (e i).symm U
  have hvu : v ⁻¹ᵁ U = u ⁻¹ᵁ U := congrArg (fun b => (Opens.map b).obj U) he.symm
  have hm : (u.app U ≫ X.presheaf.map (eqToHom hvu).op) ≫ (π i).app (v ⁻¹ᵁ U) =
      v.app U ≫ (π i).app (v ⁻¹ᵁ U) := by
    rw [Category.assoc, Scheme.Hom.naturality, ← Category.assoc]
    exact h.symm
  exact congrArg (fun t : Γ(Z, U) ⟶ Γ(D i, π i ⁻¹ᵁ v ⁻¹ᵁ U) => t a) hm

variable (π : I → (Y ⟶ X))

theorem restrict_ext
    (hs : ∀ x : X, ∃ i y, π i y = x)
    (hi : ∀ (U : X.Opens) (a b : Γ(X, U)), (∀ i, (π i).app U a = (π i).app U b) → a = b)
    (V : X.Opens) {u v : V.toScheme ⟶ Z}
    (e : ∀ i, π i ∣_ V ≫ u = π i ∣_ V ≫ v) : u = v := by
  refine hom_ext (fun i => π i ∣_ V) ?_ ?_ e
  · intro x
    obtain ⟨i, y, hy⟩ := hs x.val
    have h : y ∈ π i ⁻¹ᵁ V := show π i y ∈ V by rw [hy]; exact x.property
    exact ⟨i, ⟨y, h⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hy)⟩
  · intro U a b h
    refine hi (V.ι ''ᵁ U) a b fun i => ?_
    specialize h i
    rw [morphismRestrict_app] at h
    exact (ConcreteCategory.bijective_of_isIso
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage (π i) V U)).op)).injective h

variable [Finite I]

section
variable {R : Type} [CommRing R] {S : I → Type} [∀ i, CommRing (S i)]
  [∀ i, Algebra R (S i)] (r : I → R) [∀ i, IsLocalization.Away (r i) (S i)]

theorem clear_denominators (z : ∀ i, S i) :
    ∃ (n : ℕ) (x : I → R), ∀ i,
      z i * algebraMap R (S i) (r i) ^ n = algebraMap R (S i) (x i) := by
  choose n x hx using fun i => IsLocalization.Away.surj (r i) (z i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun i => x i * r i ^ (N - n i), fun i => ?_⟩
  have hi : n i ≤ N := hN (Set.mem_range_self i)
  rw [map_mul, map_pow, ← hx, mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

theorem clear_equalities (x y : I → R)
    (h : ∀ i, algebraMap R (S i) (x i) = algebraMap R (S i) (y i)) :
    ∃ n : ℕ, ∀ i, r i ^ n * x i = r i ^ n * y i := by
  choose n hn using fun i => IsLocalization.Away.exists_of_eq (r i) (h i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun i => ?_⟩
  have hi : n i ≤ N := hN (Set.mem_range_self i)
  rw [← Nat.sub_add_cancel hi, pow_add, mul_assoc, mul_assoc, hn]
end

abbrev resTop (V : X.Opens) : Γ(X, ⊤) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom

theorem resTop_naturality (p : Y ⟶ X) (U : X.Opens) (a : Γ(X, ⊤)) :
    p.app U (resTop U a) = resTop (p ⁻¹ᵁ U) (p.appTop a) :=
  congrArg (fun t : Γ(X, ⊤) ⟶ Γ(Y, p ⁻¹ᵁ U) => t a)
    (p.naturality (homOfLE (show U ≤ ⊤ from le_top)).op)

variable [IsAffine X] [IsAffine Y]

omit [IsAffine X] in
theorem pullback_away (p : Y ⟶ X) (r : Γ(X, ⊤)) :
    letI := (resTop (p ⁻¹ᵁ X.basicOpen r)).toAlgebra
    IsLocalization.Away (p.appTop r) Γ(Y, p ⁻¹ᵁ X.basicOpen r) :=
  (isAffineOpen_top Y).isLocalization_of_eq_basicOpen _ _ (p.preimage_basicOpen r)

theorem basic_ext
    (hi : ∀ a b : Γ(X, ⊤), (∀ i, (π i).appTop a = (π i).appTop b) → a = b)
    (r : Γ(X, ⊤)) (a b : Γ(X, X.basicOpen r))
    (e : ∀ i, (π i).app (X.basicOpen r) a = (π i).app (X.basicOpen r) b) : a = b := by
  let U := X.basicOpen r
  let S (i : I) : Type := Γ(Y, π i ⁻¹ᵁ U)
  let _ := (resTop U).toAlgebra
  let _ (i : I) := (resTop (π i ⁻¹ᵁ U)).toAlgebra
  have : IsLocalization.Away r Γ(X, U) :=
    (isAffineOpen_top X).isLocalization_of_eq_basicOpen _ _ rfl
  have hloc (i : I) : IsLocalization.Away ((π i).appTop r) (S i) := pullback_away (π i) r
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj r (a - b)
  change (a - b) * resTop U r ^ n = resTop U c at hc
  have he (i : I) : resTop (π i ⁻¹ᵁ U) ((π i).appTop c) =
      resTop (π i ⁻¹ᵁ U) ((π i).appTop 0) := by
    rw [← resTop_naturality, ← hc, map_mul, map_sub, e, sub_self, zero_mul, map_zero, map_zero]
  obtain ⟨m, hm⟩ := clear_equalities (S := S) (fun i => (π i).appTop r)
    (fun i => (π i).appTop c) (fun i => (π i).appTop 0) he
  have hz : r ^ m * c = r ^ m * 0 := hi _ _ fun i => by
    rw [map_mul, map_mul, map_pow]
    exact hm i
  have hu : IsUnit (resTop U r) := IsLocalization.Away.algebraMap_isUnit r
  apply sub_eq_zero.mp
  apply (hu.pow n).mul_right_cancel
  apply (hu.pow m).mul_left_cancel
  rw [hc, zero_mul, ← map_pow, ← map_mul, hz, mul_zero, map_zero, mul_zero]

theorem sections_ext
    (hi : ∀ a b : Γ(X, ⊤), (∀ i, (π i).appTop a = (π i).appTop b) → a = b)
    (U : X.Opens) (a b : Γ(X, U))
    (e : ∀ i, (π i).app U a = (π i).app U b) : a = b := by
  refine X.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨r, hr, hxr⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := U) ⟨x, hx⟩ trivial
  refine ⟨_, hr, hxr, basic_ext π hi r _ _ fun i => ?_⟩
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.naturality,
    CommRingCat.comp_apply, CommRingCat.comp_apply, e]

omit [IsAffine Y] in
theorem resTop_appLE (σ : Y ⟶ Y) (V U : Y.Opens) (e : U ≤ σ ⁻¹ᵁ V)
    (a : Γ(Y, ⊤)) : σ.appLE V U e (resTop V a) = resTop U (σ.appTop a) := by
  have h : Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫ σ.appLE V U e =
      σ.appTop ≫ Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
    rw [Scheme.Hom.map_appLE]
    rfl
  exact congrArg (fun t : Γ(Y, ⊤) ⟶ Γ(Y, U) => t a) h

variable {G : Type} [Group G] [Finite G] [MulAction G I] (σ : G → (Y ⟶ Y))
  (hπ : ∀ g i, σ g ≫ π (g • i) = π i)
  (hl : ∀ a : I → Γ(Y, ⊤), (∀ g i, (σ g).appTop (a (g • i)) = a i) →
    ∃ b : Γ(X, ⊤), ∀ i, (π i).appTop b = a i)
  (k : I → (Y ⟶ Z)) (hk : ∀ g i, σ g ≫ k (g • i) = k i)

include hπ hl hk in
/-- First clear denominators, then clear the equalities witnessing
equivariance. The resulting numerators are invariant before localization. -/
theorem lift_section (r : Γ(X, ⊤)) (V : Z.Opens)
    (h : ∀ i, π i ⁻¹ᵁ X.basicOpen r ≤ k i ⁻¹ᵁ V) (a : Γ(Z, V)) :
    ∃ b : Γ(X, X.basicOpen r), ∀ i, (π i).app (X.basicOpen r) b =
      (k i).appLE V (π i ⁻¹ᵁ X.basicOpen r) (h i) a := by
  let U := X.basicOpen r
  let W (i : I) := π i ⁻¹ᵁ U
  let S (i : I) : Type := Γ(Y, W i)
  let _ := (resTop U).toAlgebra
  let _ (i : I) := (resTop (W i)).toAlgebra
  have : IsLocalization.Away r Γ(X, U) :=
    (isAffineOpen_top X).isLocalization_of_eq_basicOpen _ _ rfl
  have hloc (i : I) : IsLocalization.Away ((π i).appTop r) (S i) := pullback_away (π i) r
  let z (i : I) := (k i).appLE V (W i) (h i) a
  let d (i : I) := (π i).appTop r
  obtain ⟨n, x, hx⟩ := clear_denominators (S := S) d z
  change ∀ i, z i * resTop (W i) (d i) ^ n = resTop (W i) (x i) at hx
  have hd (g : G) (i : I) : (σ g).appTop (d (g • i)) = d i :=
    congrArg (fun t : Y ⟶ X => t.appTop r) (hπ g i)
  have eq (p : G × I) : resTop (W p.2) ((σ p.1).appTop (x (p.1 • p.2))) =
      resTop (W p.2) (x p.2) := by
    obtain ⟨g, i⟩ := p
    have e : W i ≤ σ g ⁻¹ᵁ W (g • i) := by
      change W i ≤ (σ g ≫ π (g • i)) ⁻¹ᵁ U
      rw [hπ]
    have he : (k (g • i)).appLE V _ (h _) ≫ (σ g).appLE _ _ e =
        (k i).appLE V _ (h i) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      congr 1
      exact hk g i
    have hz : (σ g).appLE _ _ e (z (g • i)) = z i :=
      congrArg (fun t : Γ(Z, V) ⟶ Γ(Y, W i) => t a) he
    dsimp only
    rw [← resTop_appLE _ _ _ e, ← hx, ← hx, map_mul, map_pow, hz, resTop_appLE, hd]
  obtain ⟨m, hm⟩ := clear_equalities (S := fun p : G × I => S p.2)
    (fun p : G × I => d p.2) (fun p => (σ p.1).appTop (x (p.1 • p.2))) (fun p => x p.2) eq
  obtain ⟨c, hc⟩ := hl (fun i => d i ^ m * x i) fun g i => by
    rw [map_mul, map_pow, hd]
    exact hm (g, i)
  have hu : IsUnit (resTop U r) := IsLocalization.Away.algebraMap_isUnit r
  obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp (hu.pow (n + m))
  refine ⟨resTop U c * u, fun i => ?_⟩
  change (π i).app U _ = z i
  rw [map_mul, resTop_naturality, hc, map_mul, map_pow, ← hx,
    mul_comm _ (z i * _), mul_assoc (z i), ← pow_add, mul_assoc (z i)]
  dsimp only [d, W]
  rw [← resTop_naturality, ← map_pow, ← map_mul, hu', map_one, mul_one]

variable (hi : ∀ a b : Γ(X, ⊤), (∀ i, (π i).appTop a = (π i).appTop b) → a = b)
  (hs : ∀ x : X, ∃ i y, π i y = x)
  (hc : ∀ i, IsClosedMap (π i))
  (ho : ∀ i j y z, π i y = π j z → k i y = k j z)

include hπ hl hk hi in
theorem lift_basic (r : Γ(X, ⊤)) (V : Z.Opens) (hV : IsAffineOpen V)
    (h : ∀ i, π i ⁻¹ᵁ X.basicOpen r ≤ k i ⁻¹ᵁ V) :
    ∃ q : (X.basicOpen r).toScheme ⟶ Z, ∀ i,
      π i ∣_ X.basicOpen r ≫ q = (π i ⁻¹ᵁ X.basicOpen r).ι ≫ k i := by
  let U := X.basicOpen r
  choose b hb using lift_section π σ hπ hl k hk r V h
  let φ : Γ(Z, V) →+* Γ(X, U) := {
    toFun := b
    map_zero' := basic_ext π hi r _ _ fun i => by rw [hb, map_zero, map_zero]
    map_one' := basic_ext π hi r _ _ fun i => by rw [hb, map_one, map_one]
    map_add' x y := basic_ext π hi r _ _ fun i => by rw [hb, map_add, map_add, hb, hb]
    map_mul' x y := basic_ext π hi r _ _ fun i => by rw [hb, map_mul, map_mul, hb, hb]
  }
  refine ⟨U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec, fun i => ?_⟩
  have eq : CommRingCat.ofHom φ ≫ (π i).app U = (k i).appLE V _ (h i) :=
    CommRingCat.hom_ext (RingHom.ext fun a => hb a i)
  rw [← Scheme.Opens.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, eq,
    Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, hV.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]

include hπ hl hk hi hs hc ho in
/-- The images of the complements of target neighborhoods are closed.
Deleting them leaves a neighborhood on which all sheets land in the same
affine open of the target. -/
theorem lift_near (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ q : U.toScheme ⟶ Z,
      ∀ i, π i ∣_ U ≫ q = (π i ⁻¹ᵁ U).ι ≫ k i := by
  obtain ⟨j, y, rfl⟩ := hs x
  obtain ⟨V, hV, hy, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := k j y) trivial
  let W : X.Opens := ⟨(⋃ i, π i '' (k i ⁻¹ᵁ V : Set Y)ᶜ)ᶜ,
    (isClosed_iUnion_of_finite fun i => hc i _ (k i ⁻¹ᵁ V).isOpen.isClosed_compl).isOpen_compl⟩
  have hx : π j y ∈ W := by
    intro h
    obtain ⟨i, z, hz, he⟩ := Set.mem_iUnion.mp h
    exact hz (show k i z ∈ V by rw [ho i j z y he]; exact hy)
  obtain ⟨r, hr, hxr⟩ := (isAffineOpen_top X).exists_basicOpen_le (V := W) ⟨π j y, hx⟩ trivial
  refine ⟨X.basicOpen r, hxr, lift_basic π σ hπ hl k hk hi r V hV ?_⟩
  intro i z hz
  by_contra he
  exact hr (show π i z ∈ X.basicOpen r from hz) (Set.mem_iUnion.mpr ⟨i, z, he, rfl⟩)

include hπ hl hk hi hs hc ho in
theorem existsUnique_desc :
    ∃! q : X ⟶ Z, ∀ i, π i ≫ q = k i := by
  choose U hx q hq using lift_near π σ hπ hl k hk hi hs hc ho
  have hu : IsOpenCover U := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  let 𝒰 := X.openCoverOfIsOpenCover U hu
  have eq (x y : X) :
      pullback.fst (U x).ι (U y).ι ≫ q x = pullback.snd (U x).ι (U y).ι ≫ q y := by
    rw [← cancel_epi (isPullback_opens_inf (U x) (U y)).isoPullback.hom,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    apply restrict_ext π hs (sections_ext π hi)
    intro i
    rw [morphismRestrict_homOfLE_assoc, morphismRestrict_homOfLE_assoc, hq, hq,
      Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  let l := 𝒰.glueMorphisms q eq
  have hl' (x : X) : (U x).ι ≫ l = q x := Scheme.Cover.ι_glueMorphisms ..
  have fac (i : I) : π i ≫ l = k i := by
    refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _
      (hu.comap (π i).base.1)) _ _ fun x => ?_
    change X at x
    change (π i ⁻¹ᵁ U x).ι ≫ π i ≫ l = (π i ⁻¹ᵁ U x).ι ≫ k i
    rw [← morphismRestrict_ι_assoc, hl', hq]
  exact ⟨l, fac, fun t ht => hom_ext (D := fun _ => Y) π hs (sections_ext π hi)
    (fun i => (ht i).trans (fac i).symm)⟩

end Liu1912.CurveQuotient.Descent
