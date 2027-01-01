module

public import CurveQuotientStalk

/-! Compatible coordinates on the three curves. At a free pair, pullback
by the label itself transports the upper chart. At a fixed pair, the
completed middle ring is exactly the fixed subring of the upper disc. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory

theorem germConstant_pull {X Y : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (f : Y ⟶ X)
    (y : Y) (z : ℂ) :
    stalkPull f y (germConstant π (f y) z) = germConstant (f ≫ π) y z := by
  let x : (⊤ : X.Opens) := ⟨f y, by simp⟩
  let t : f ⁻¹ᵁ (⊤ : X.Opens) := ⟨y, by simp⟩
  rw [germConstant_eq π x z, germConstant_eq (f ≫ π) t z, constant_pullback π f,
    ← completedPull_rfl, completedPull, FormalMap.pull_affine,
    pointPull_germ f rfl le_rfl x.property t.property, Scheme.Hom.appLE_eq_app]
  rfl

end Liu1912.CurveScheme

namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

variable (y : Y) (j : I) (π : X ⟶ Spec (.of ℂ))

theorem label_base_pull (a : completedAt (f y)) :
    stalkPull (label ρ f hf j) y
      (completedPull (toBase ρ f hf I) (label_over ρ f hf y j) a) = stalkPull f y a := by
  rw [← completedPull_rfl, ← completedPull_rfl]
  exact DFunLike.congr_fun (pull_comp _ _ _ (label_toBase ρ f hf j)
    (label_over ρ f hf y j) rfl rfl) a

theorem label_constant (z : ℂ) :
    stalkPull (label ρ f hf j) y
      (germConstant (toBase ρ f hf I ≫ π) (label ρ f hf j y) z) =
    germConstant (f ≫ π) y z := by
  rw [germConstant_pull, ← Category.assoc, label_toBase]

theorem label_inertia (s : G) (hs : (ρ s).asIso.hom y = y) (hj : s • j = j)
    (r : completedAt (label ρ f hf j y)) :
    completedPull (ρ s).asIso.hom hs (stalkPull (label ρ f hf j) y r) =
      stalkPull (label ρ f hf j) y r := by
  have he : (ρ s).asIso.hom ≫ label ρ f hf j = label ρ f hf j := by
    simpa only [hj] using label_deck ρ f hf s j
  rw [← completedPull_rfl]
  exact DFunLike.congr_fun (pull_comp _ _ _ he rfl hs rfl) r


/-- Identification of both arrows through the intermediate curve. The first
substitution is for Z → X, the second for the map Y → Z at the label j. -/
def TwoMaps (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O)
    (lower upper : O →+* O) : Prop :=
  ∃ e : completedAt (label ρ f hf j y) ≃+* O,
    ComplexDisc (toBase ρ f hf I ≫ π) (label ρ f hf j y) e ∧
    (∀ a, e (completedPull (toBase ρ f hf I) (label_over ρ f hf y j) a) = lower (d a)) ∧
    (∀ r, dc (stalkPull (label ρ f hf j) y r) = upper (e r))

variable {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {t : completedAt (f y)} {s : G} {hs : (ρ s).asIso.hom y = y}

/-- At a fixed label, the projection has exactly the inertia-invariant image.
Surjectivity onto that subring uses the actual composite to the base. -/
theorem fixed_image (C : BranchChart π f y t (ρ s).asIso.hom hs d dc) (hj : s • j = j)
    (z : completedAt y) :
    (∃ r, stalkPull (label ρ f hf j) y r = z) ↔
      completedPull (ρ s).asIso.hom hs z = z := by
  constructor
  · rintro ⟨r, rfl⟩
    exact label_inertia ρ f hf y j s hs hj r
  · intro h
    have hd : discTwist (dc z) = dc z := (C.inertia z).symm.trans (congrArg dc h)
    obtain ⟨a, ha⟩ := (disc_fixed_iff (dc z)).mp hd
    refine ⟨completedPull (toBase ρ f hf I) (label_over ρ f hf y j) (d.symm a), dc.injective ?_⟩
    rw [label_base_pull, C.pull, RingEquiv.apply_symm_apply, ha]



theorem fixed_chart (C : BranchChart π f y t (ρ s).asIso.hom hs d dc) (hj : s • j = j)
    (hi : Function.Injective (stalkPull (label ρ f hf j) y)) :
    TwoMaps ρ f hf y j π d dc (RingHom.id O) discBaseChange := by
  let P := completedPull (toBase ρ f hf I) (label_over ρ f hf y j)
  let F := stalkPull (label ρ f hf j) y
  have eq (a : completedAt (f y)) : dc (F (P a)) = discBaseChange (d a) :=
    (congrArg dc (label_base_pull ρ f hf y j a)).trans (C.pull a)
  have hb : Function.Bijective P := by
    constructor
    · intro a b h
      exact d.injective (discBaseChange_injective
        ((eq a).symm.trans ((congrArg (fun z => dc (F z)) h).trans (eq b))))
    · intro r
      have h : discTwist (dc (F r)) = dc (F r) :=
        (C.inertia _).symm.trans (congrArg dc (label_inertia ρ f hf y j s hs hj r))
      obtain ⟨a, ha⟩ := (disc_fixed_iff _).mp h
      refine ⟨d.symm a, hi (dc.injective ?_)⟩
      exact (eq _).trans (by rw [RingEquiv.apply_symm_apply, ha])
  let v := RingEquiv.ofBijective P hb
  let e := v.symm.trans d
  have up (r) : dc (F r) = discBaseChange (e r) := by
    obtain ⟨a, rfl⟩ := v.surjective r
    rw [show e (v a) = d a from congrArg d (v.symm_apply_apply a)]
    exact eq a
  refine ⟨e, fun z => ?_, fun a => congrArg d (v.symm_apply_apply a), up⟩
  apply discBaseChange_injective
  rw [← up, discBaseChange_C]
  exact (congrArg dc (label_constant ρ f hf y j π z)).trans (C.above z)

theorem free_chart (h : ComplexDisc (f ≫ π) y dc)
    (lower : O →+* O) (hbase : ∀ a, dc (stalkPull f y a) = lower (d a))
    (hb : Function.Bijective (stalkPull (label ρ f hf j) y)) :
    TwoMaps ρ f hf y j π d dc lower (RingHom.id O) := by
  let e := (RingEquiv.ofBijective (stalkPull (label ρ f hf j) y) hb).trans dc
  exact ⟨e, fun z => (congrArg dc (label_constant ρ f hf y j π z)).trans (h z),
    fun a => (congrArg dc (label_base_pull ρ f hf y j a)).trans (hbase a), fun _ => rfl⟩


end Liu1912.CurveQuotient
