module

public import CurveHitDisc

/-! The open where the discriminant is a unit is independent of
the frame. In these coordinates it is the union of the principal
opens of the descended coefficients. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open TopologicalSpace AlgebraicGeometry CategoryTheory Limits CurveScheme

namespace Discriminant
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
    [Fintype R] {H : Section η π d σ deck F} (D : Discriminant H)

def regular : X.Opens := ⨆ x, X.basicOpen (D.coeff x)

theorem unit_mem (x) {a : X} (h : a ∈ F.U x)
    (e : IsUnit (X.presheaf.germ _ a h (D.coeff x))) : a ∈ D.regular :=
  Opens.mem_iSup.mpr ⟨x, (X.mem_basicOpen _ _ h).mpr e⟩

def onChart (i : Chart F.U) : Γ(X, i.S) := DifferentialAtlas.res i.le (D.coeff i.src)

theorem chart_pull (i : Chart F.U) :
    d.app i.S (D.onChart i) = H.value i (weylDisc P) := by
  have e : DifferentialAtlas.res i.le ≫ d.app i.S =
      d.app (F.U i.src) ≫ DifferentialAtlas.res (d.preimage_mono i.le) := d.naturality _
  have hh := congrArg (fun m : Γ(X, F.U i.src) ⟶ Γ(Z, d ⁻¹ᵁ i.S) =>
    m (D.coeff i.src)) e
  dsimp only at hh
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, D.pull] at hh
  exact hh

variable [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]

theorem transition {i j : Chart F.U} (f : i ⟶ j) :
    res f (D.onChart j) = (ratio F.frame f).val ^ Fintype.card R * D.onChart i := by
  have := IsSchemeTheoreticallyDominant.of_isDominant d
  apply d.app_injective i.S
  have he : res f ≫ d.app i.S = d.app j.S ≫ auxRes d f := d.naturality _
  have e : d.app i.S (res f (D.onChart j)) = auxRes d f (d.app j.S (D.onChart j)) :=
    congrArg (fun m : Γ(X, j.S) ⟶ Γ(Z, d ⁻¹ᵁ i.S) => m (D.onChart j)) he
  rw [e, D.chart_pull, map_mul, map_pow, D.chart_pull]
  exact H.weighted f _ (weylDisc P) weylDisc_homogeneous

theorem regular_iff (x) {a : X} (ha : a ∈ F.U x) :
    a ∈ D.regular ↔ IsUnit (X.presheaf.germ _ a ha (D.coeff x)) := by
  refine ⟨fun h => ?_, D.unit_mem x ha⟩
  obtain ⟨y, hy⟩ := Opens.mem_iSup.mp h
  have he := X.basicOpen_le (D.coeff y) hy
  obtain ⟨S, hS, hs, e⟩ := exists_isAffineOpen_mem_and_subset
    (x := a) (U := F.U x ⊓ F.U y) ⟨ha, he⟩
  let i : Chart F.U := ⟨x, S, hS, e.trans inf_le_left⟩
  let j : Chart F.U := ⟨y, F.U y, F.affine y, le_rfl⟩
  let f := homOfLE (show i ≤ j from e.trans inf_le_right)
  have uj : IsUnit (X.presheaf.germ i.S a hs (res f (D.onChart j))) := by
    unfold res onChart DifferentialAtlas.res
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (X.mem_basicOpen _ _ he).mp hy
  rw [D.transition f, map_mul] at uj
  have ui := isUnit_of_mul_isUnit_right uj
  unfold onChart DifferentialAtlas.res at ui
  rw [TopCat.Presheaf.germ_res_apply] at ui
  exact ui

omit [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d] in
theorem nonempty (hs : H.simple) (x : DifferentialAtlas.ClosedPoint X) : Nonempty D.regular := by
  have hn : D.coeff x ≠ 0 := by
    intro e
    exact hs x _ (D.pull x) (by rw [e, map_zero]; exact Ideal.zero_mem _)
  have he : genericPoint X ∈ F.U x :=
    (genericPoint_spec X).specializes (Set.mem_univ x.val) |>.mem_open (F.U x).isOpen (F.mem x)
  refine ⟨⟨_, D.unit_mem x he ?_⟩⟩
  change IsUnit (M := X.functionField) (X.presheaf.germ (F.U x) _ he (D.coeff x))
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (germ_injective_of_isIntegral X _ he)).mpr hn)

end Discriminant

end Liu1912.Cartan.Based.PairGlue
