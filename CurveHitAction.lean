module

public import CurveHitSection

/-! Equivariance on the diagram torsor suffices on the base.
The full semidirect product acts on the tautological lift. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

namespace Section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
    (H : Section η π d σ deck F) {i j k : Chart F.U}

def pull {d : Z ⟶ X} (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d)
    (S : X.Opens) (a : Δ) : Γ(Z, d ⁻¹ᵁ S) ⟶ Γ(Z, d ⁻¹ᵁ S) :=
  CommRingCat.ofHom (deckMap σ (stable_preimage σ d deck S) a)

theorem pull_res {S T : X.Opens} (le : S ≤ T) (a : Δ) :
    DifferentialAtlas.res (d.preimage_mono le) ≫ pull σ deck S a =
      pull σ deck T a ≫ DifferentialAtlas.res (d.preimage_mono le) := by
  change Z.presheaf.map _ ≫ (σ a).asIso.hom.appLE _ _ _ =
    (σ a).asIso.hom.appLE _ _ _ ≫ Z.presheaf.map _
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem pull_base (S : X.Opens) (a : Δ) (x : Γ(X, S)) :
    pull σ deck S a (d.app S x) = d.app S x := by
  let _ := (d.app S).hom.toAlgebra
  let _ := deckAction σ (stable_preimage σ d deck S)
  have := deck_scalar σ d deck S
  have eq := smul_comm a⁻¹ x (1 : Γ(Z, d ⁻¹ᵁ S))
  rw [Algebra.smul_def, Algebra.smul_def, smul_one, mul_one] at eq
  change deckMap σ (stable_preimage σ d deck S) a⁻¹⁻¹ _ = _ at eq
  rw [inv_inv] at eq
  exact eq

theorem onW_factor (η : Δ →* P.Aut) (g : GroupOf η) (b : weylRing P) :
    onW (symmetries η g) b = onW (η (Based.diagram η g)) b := by
  apply Subtype.ext
  change transport (g.left.val * η g.right) b.val = transport (η g.right) b.val
  rw [transport_mul, AlgHom.comp_apply]
  exact (onW (η g.right) b).property g.left

theorem twisted (i : Chart F.U) (g : GroupOf η) :
    Twisted (H.morph i) (pull σ deck i.S (Based.diagram η g)) (symmetries η g⁻¹) := by
  intro b
  rw [onW_factor, map_inv]
  let a := Based.diagram η g
  have e := congrArg (fun m : Γ(Z, d ⁻¹ᵁ F.U i.src) ⟶ Γ(Z, d ⁻¹ᵁ i.S) =>
    m (H.h i.src b)) (pull_res (d := d) (σ := σ) (deck := deck) i.le a)
  refine e.trans ?_
  change DifferentialAtlas.res (d.preimage_mono i.le)
    (deckMap σ (stable_preimage σ d deck (F.U i.src)) a (H.h i.src b)) = _
  rw [H.equiv]
  rfl

end Section

end Liu1912.Cartan.Based.PairGlue
