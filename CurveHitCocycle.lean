module

public import CurveHitAction

/-! All maps used by the gluing functor are induced by h.
Restrictions commute with the contravariant deck action. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

variable {A B C : CommRingCat.{0}} {h : invRing P ⟶ A} {k : invRing P ⟶ B}
    {f : A ⟶ B} {u : Bˣ}

theorem weighted_id [Finite P.weylGroup] {f : A ⟶ A} {u : Aˣ}
    (w : Weighted h h f u) (hf : f = 𝟙 A) (hu : u = 1) : w.restrict = 𝟙 _ := by
  subst f u
  exact restrict_id w

theorem weighted_comp [Finite P.weylGroup] {l : invRing P ⟶ C} {g : B ⟶ C}
    {r : A ⟶ C} {v y : Cˣ} (w : Weighted h k f u) (z : Weighted k l g v)
    (e : Weighted h l r y) (hr : r = f ≫ g) (hy : y.val = g u.val * v.val) :
    e.restrict = w.restrict ≫ z.restrict := by
  subst r
  exact w.restrict_comp z e hy

theorem lift_one {a : A ⟶ A} {g : P.Aut} (e : Twisted h a g)
    (ha : a = 𝟙 A) (hg : g = 1) : e.lift = 𝟙 _ := by
  subst a g
  exact lift_id e

theorem lift_mul {a b c : A ⟶ A} {g v z : P.Aut}
    (x : Twisted h a g) (y : Twisted h b v) (e : Twisted h c z)
    (hc : c = a ≫ b) (hz : z = v * g) :
    e.lift = x.lift ≫ y.lift := by
  subst c z
  exact x.lift_comp y e

namespace Section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
    (H : Section η π d σ deck F) {i j k : Chart F.U}

variable [Finite P.weylGroup]

def data : Data F.U d where
  B i := pairRing (H.morph i)
  j i := left (H.morph i)
  r f := (H.weighted f).restrict
  r_id i := weighted_id _ (by
    change Z.presheaf.map (𝟙 _) = _
    rw [Z.presheaf.map_id]) (scalar_id _ _ _)
  r_comp f g := weighted_comp _ _ _ (by
    unfold auxRes
    rw [← Functor.map_comp]
    rfl) (scalar_comp _ _ f g)
  square f := (H.weighted f).pushout

def action : Deck H.data (σ.comp (Based.diagram η)) (fun g => deck (Based.diagram η g)) where
  a i g := (H.twisted i g).lift
  one i := lift_one _ (by
    apply CommRingCat.hom_ext
    change deckMap σ _ (Based.diagram η 1) = _
    rw [map_one, deckMap_one]
    rfl) (by rw [inv_one, map_one])
  mul i g h := lift_mul _ _ _ (by
    apply CommRingCat.hom_ext
    change deckMap σ _ (Based.diagram η (g * h)) = _
    rw [map_mul, deckMap_mul]
    rfl) (by rw [mul_inv_rev, map_mul])
  compat f g := (H.twisted _ g).lift_change (H.twisted _ g) (H.weighted f)
    (pull_res (Chart.sub f) _) (pull_base _ _ _)
  aux i g := (H.twisted i g).lift_left

def coordinates : Coordinates η π deck H.action where
  h := H.value
  t i := right (H.morph i)
  product i := product (H.morph i)
  linear i g v := (H.twisted i g).lift_linear v
  frame := subframe F.frame
  change f := by
    refine ⟨ratio F.frame f, ratio_change _ _, fun v => ?_⟩
    exact (congrArg (fun r => r.hom (lin v)) (H.weighted f).restrict_right).trans
      (dilate_lin _ _ v)

end Section

end Liu1912.Cartan.Based.PairGlue
