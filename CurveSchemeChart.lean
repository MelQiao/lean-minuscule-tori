module

public import CurveSchemeMap
public import CurveSchemeParameter

/-! Formal coordinates on the actual pointed cover. All constants come
from the structure map of the scheme. The base coordinate is prescribed. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic Curve
open scoped Pointwise

variable {X Y : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (f : Y ⟶ X)

def germConstant (x : X) (z : ℂ) : completedAt x :=
  algebraMap (X.presheaf.stalk x) _ (pointPull π (rfl : π x = π x)
    ((Spec (.of ℂ)).presheaf.germ ⊤ (π x) (by simp) ((Scheme.ΓSpecIso (.of ℂ)).inv z)))

def ComplexDisc (x : X) (d : completedAt x ≃+* O) : Prop :=
  ∀ z : ℂ, d (germConstant π x z) = PowerSeries.C z

theorem germConstant_eq {U : X.Opens} (a : U) (z : ℂ) :
    germConstant π a.val z = algebraMap (X.presheaf.stalk a.val) _
      (X.presheaf.germ U a.val a.property (constants π U z)) := by
  unfold germConstant
  rw [pointPull_germ π rfl (U := ⊤) (V := U) (by simp) (by simp) a.property]
  rfl

theorem chart_iff {U : X.Opens} (hU : IsAffineOpen U) (a : U)
    [(hU.primeIdealOf a).asIdeal.IsMaximal] (d : completedAt a.val ≃+* O) :
    letI := (constants π U).toAlgebra
    ComplexChart (hU.primeIdealOf a).asIdeal ((sectionToStalk hU a).trans d) ↔
      ComplexDisc π a.val d := by
  let _ := (constants π U).toAlgebra
  unfold ComplexChart ComplexDisc
  apply forall_congr'
  intro z
  rw [RingEquiv.trans_apply, sectionToStalk_apply, germConstant_eq π a]
  rfl

theorem pull_iff {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (y : Y) (hy : f y ∈ U) [(hU.primeIdealOf ⟨f y, hy⟩).asIdeal.IsMaximal]
    [(hV.primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal] (d : completedAt (f y) ≃+* O)
    (dc : completedAt y ≃+* O) (F : O →+* O) :
    ((sectionToStalk hV ⟨y, hy⟩).trans dc).toRingHom.comp
      (FormalMap.pull (f.app U).hom (comap_point f hU hV y hy).le) =
      F.comp ((sectionToStalk hU ⟨f y, hy⟩).trans d).toRingHom ↔
    ∀ a, dc (stalkPull f y a) = F (d a) := by
  let a := sectionToStalk hU ⟨f y, hy⟩
  let b := sectionToStalk hV ⟨y, hy⟩
  let P := FormalMap.pull (f.app U).hom (comap_point f hU hV y hy).le
  have e (x) : stalkPull f y (a x) = b (P x) :=
    DFunLike.congr_fun (pull_square f hU hV y hy) x
  constructor
  · intro E x
    obtain ⟨z, rfl⟩ := a.surjective x
    rw [e]
    exact DFunLike.congr_fun E z
  · intro E
    apply RingHom.ext
    intro z
    change dc (b (P z)) = F (d (a z))
    rw [← e, E]

/-- Full formal compatibility, including the geometric inertia automorphism. -/
structure BranchChart (y : Y) (t : completedAt (f y)) (σ : Y ⟶ Y) (hs : σ y = y)
    (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) : Prop where
  base : ComplexDisc π (f y) d
  above : ComplexDisc (f ≫ π) y dc
  parameter : d t = PowerSeries.X
  pull : ∀ a, dc (stalkPull f y a) = discBaseChange (d a)
  inertia : ∀ z, dc (completedPull σ hs z) = discTwist (dc z)

structure OrdinaryChart (y : Y) (t : completedAt (f y))
    (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) : Prop where
  base : ComplexDisc π (f y) d
  above : ComplexDisc (f ≫ π) y dc
  parameter : d t = PowerSeries.X
  pull : ∀ a, dc (stalkPull f y a) = d a

section
variable {π f} {y : Y} {t : completedAt (f y)} {σ : Y ⟶ Y} {hs : σ y = y}
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}

theorem BranchChart.square (h : BranchChart π f y t σ hs d dc) :
    ∃ u : completedAt y, Irreducible u ∧ dc u = PowerSeries.X ∧
      stalkPull f y t = u ^ 2 ∧ completedPull σ hs u = -u ∧
      ∀ w : completedAt y, stalkPull f y t = w ^ 2 → w = u ∨ w = -u := by
  let u := dc.symm PowerSeries.X
  have hu : dc u = PowerSeries.X := dc.apply_symm_apply _
  have he : stalkPull f y t = u ^ 2 := by
    apply dc.injective
    rw [h.pull, h.parameter, discBaseChange_X, map_pow, hu]
  have : IsDomain (completedAt y) := dc.injective.isDomain dc.toRingHom
  refine ⟨u, PowerSeries.irreducible_X.map dc.symm, hu, he, ?_, fun w hw =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (hw.symm.trans he)⟩
  apply dc.injective
  rw [h.inertia, map_neg, hu, discTwist_X]

theorem OrdinaryChart.parameter_above (h : OrdinaryChart π f y t d dc) :
    Irreducible (stalkPull f y t) ∧ dc (stalkPull f y t) = PowerSeries.X := by
  rw [← MulEquiv.irreducible_iff dc, h.pull, h.parameter]
  exact ⟨PowerSeries.irreducible_X, rfl⟩
end

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [LocallyOfFiniteType π]
  (hdim : topologicalKrullDim X = 1)
  (hnX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))

include hdim hnX in
theorem disc_of_parameter (x : X) (hx : IsClosed {x}) (t : completedAt x) (ht : Irreducible t) :
    ∃ d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t = PowerSeries.X := by
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  let a : U := ⟨x, hu⟩
  let _ := (constants π U).toAlgebra
  have : Nonempty U := ⟨a⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := dedekind_sections hU hdim.le hnX
  have : Algebra.FiniteType ℂ Γ(X, U) := finiteType_sections π hU
  obtain ⟨hm, hp⟩ := closed_prime hU a hx (by rw [hdim]; exact zero_lt_one)
  let i := sectionToStalk hU a
  obtain ⟨d, hd, he⟩ := prescribe _ hp (i.symm t) (ht.map i.symm)
  refine ⟨i.symm.trans d, (chart_iff π hU a _).mp ?_, he⟩
  intro z
  change d (i.symm (i _)) = _
  rw [RingEquiv.symm_apply_apply]
  exact hd z

variable [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hnY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (hG : letI := (genericPull f).toAlgebra
        letI := fieldAction ρ
        IsGaloisGroup G X.functionField Y.functionField)
  (y : Y) (hx : IsClosed {f y})

include hf hG hdim hnX hnY hx in
set_option maxHeartbeats 800000 in
theorem charts (t : completedAt (f y)) (d : completedAt (f y) ≃+* O)
    (hd : ComplexDisc π (f y) d) (ht : d t = PowerSeries.X) :
    ((∀ g, (ρ g).asIso.hom y = y → g = 1) →
      ∃ dc : completedAt y ≃+* O, OrdinaryChart π f y t d dc) ∧
    ∀ s : G, s ≠ 1 → ∀ h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s,
      ∃ dc : completedAt y ≃+* O, BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
  let hV := hU.preimage f
  let hv := stable_preimage ρ f hf U
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ hv
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Algebra.FiniteType ℂ Γ(Y, f ⁻¹ᵁ U) := finiteType_sections (f ≫ π) hV
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  have := dedekind_sections hU hdim.le hnX
  have := dedekind_above f hU hdim.le hnY
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
  have hg : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := galois_sections ρ f hf hU hnX hG
  have := hg.commutes
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  obtain ⟨hm, hp⟩ := closed_prime hU ⟨f y, hy⟩ hx (by rw [hdim]; exact zero_lt_one)
  let c : p.primesOver Γ(Y, f ⁻¹ᵁ U) := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
  have : (hV.primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let a := sectionToStalk hU ⟨f y, hy⟩
  let b := sectionToStalk hV ⟨y, hy⟩
  have hab := (chart_iff π hU ⟨f y, hy⟩ d).mpr hd
  have stab (g : G) : g • c = c ↔ (ρ g).asIso.hom y = y :=
    Subtype.ext_iff.trans (deck_stabilizer ρ hv hV g ⟨y, hy⟩)
  have hc (dc : AdicCompletion c.val Γ(Y, f ⁻¹ᵁ U) ≃+* O) (hdc : ComplexChart c.val dc) :
      ComplexDisc (f ≫ π) y (b.symm.trans dc) := by
    apply (chart_iff (f ≫ π) hV ⟨y, hy⟩ _).mp
    intro z
    change dc (b.symm (b _)) = _
    rw [RingEquiv.symm_apply_apply]
    exact hdc z
  have hpull (dc : AdicCompletion c.val Γ(Y, f ⁻¹ᵁ U) ≃+* O) (F : O →+* O)
      (e : dc.toRingHom.comp (CompletedFibre.baseMap p _ hp c) = F.comp (a.trans d).toRingHom) :
      ∀ r, (b.symm.trans dc) (stalkPull f y r) = F (d r) := by
    rw [baseMap_eq_pull] at e
    apply (pull_iff f hU hV y hy d (b.symm.trans dc) F).mp
    apply RingHom.ext
    intro z
    change dc (b.symm (b _)) = _
    rw [RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun e z
  constructor
  · intro h
    obtain ⟨dc, hdc, e⟩ := unramified_coordinates G p hp c (a.trans d) hab
      (fun g hg => h g ((stab g).mp hg))
    exact ⟨b.symm.trans dc, hd, hc dc hdc, ht, hpull dc (RingHom.id O) e⟩
  · intro s hs h
    have hs' (g : G) : g • c = c ↔ g = 1 ∨ g = s := (stab g).trans (h g)
    have fix := (hs' s).mpr (.inr rfl)
    have inv : s⁻¹ = s := ((hs' s⁻¹).mp (inv_smul_eq_iff.mpr fix.symm)).resolve_left
      (inv_ne_one.mpr hs)
    obtain ⟨dc, hdc, e⟩ := ramified_coordinates G p hp c (a.trans d) hab s hs' hs
    refine ⟨b.symm.trans dc, hd, hc dc hdc, ht, hpull dc discBaseChange e, ?_⟩
    intro z
    obtain ⟨r, rfl⟩ := b.surjective z
    have commute : completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) (b r) =
        b (inertiaMap p c G s fix r) := by
      refine DFunLike.congr_fun (deck_square ρ hv hV s ⟨y, hy⟩ ⟨y, hy⟩
        ((h s).mpr (.inr rfl)) (inertiaMap p c G s fix) ?_) r
      intro x
      rw [inv]
      exact inertia_affine p c G s fix x
    rw [commute]
    change dc (b.symm (b _)) = discTwist (dc (b.symm (b r)))
    exact (congrArg dc (b.symm_apply_apply _)).trans
      ((inertia_sign p hp c G s fix hs (a.trans d) dc e r).trans
        (congrArg discTwist (congrArg dc (b.symm_apply_apply r).symm)))

end Liu1912.CurveScheme
