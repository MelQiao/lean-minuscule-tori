module

public import CurveHitRegular

/-! The same h supplies every affine fibre product over the regular
open and all the affine data centred at the branch points. Shrinking
is only needed at the former. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme
open TopologicalSpace
namespace Discriminant
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
    [Fintype R] {H : Section η π d σ deck F} (D : Discriminant H)

variable [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]

theorem center_exists (x : DifferentialAtlas.ClosedPoint X) :
    ∃ i : Chart F.U, ∃ _ : x.val ∈ i.S, i.src = x ∧
      (x.val ∈ D.regular → i.S ≤ D.regular ∧ IsUnit (D.onChart i)) := by
  by_cases e : x.val ∈ D.regular
  · let i : Chart F.U := ⟨x, X.basicOpen (D.coeff x), (F.affine x).basicOpen _,
      X.basicOpen_le _⟩
    have h := (X.mem_basicOpen _ _ (F.mem x)).mpr ((D.regular_iff x (F.mem x)).mp e)
    exact ⟨i, h, rfl, fun _ => ⟨le_iSup (fun y => X.basicOpen (D.coeff y)) x,
      X.toRingedSpace.isUnit_res_basicOpen (D.coeff x)⟩⟩
  · exact ⟨⟨x, F.U x, F.affine x, le_rfl⟩, F.mem x, rfl, fun h => (e h).elim⟩

def centers [Finite P.weylGroup] (hs : H.simple) : Centers H.coordinates D.regular := by
  choose i h ei hi using D.center_exists
  refine { idx := fun x hx => i ⟨x, hx⟩
           mem := fun x hx => h ⟨x, hx⟩
           disc := fun x hx => D.onChart (i ⟨x, hx⟩)
           disc_eq := fun x hx => D.chart_pull _
           regular := ?_
           simple := ?_
           shrunk := fun x hx => hi ⟨x, hx⟩ }
  · intro x hx
    unfold onChart DifferentialAtlas.res
    rw [TopCat.Presheaf.germ_res_apply]
    exact D.regular_iff _ _
  · intro x hx
    let y : DifferentialAtlas.ClosedPoint X := ⟨x, hx⟩
    unfold onChart DifferentialAtlas.res
    rw [TopCat.Presheaf.germ_res_apply]
    have eq (z : DifferentialAtlas.ClosedPoint X) (ez : z = y) (m : x ∈ F.U z) :
        X.presheaf.germ (F.U z) x m (D.coeff z) ∉
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 := by
      subst z
      exact hs y _ (D.pull y)
    exact eq _ (ei y) _

end Discriminant

end Liu1912.Cartan.Based.PairGlue
