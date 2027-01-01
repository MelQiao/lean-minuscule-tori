module

public import CurvePairGlobal

/-! Semilinear actions on the chart algebras give a deck action on
the global scheme, equivariant over the auxiliary scheme. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits Opposite

variable {X Z : Scheme.{0}} {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {G : Type} [Group G] (D : Data O d) (σ : G →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d)

theorem stable (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (S : X.Opens) (g : G) :
    d ⁻¹ᵁ S ≤ (σ g).asIso.hom ⁻¹ᵁ (d ⁻¹ᵁ S) := by
  rw [← Scheme.Hom.comp_preimage, deck]

structure Deck where
  a : ∀ i, G → (D.B i ⟶ D.B i)
  one : ∀ i, a i 1 = 𝟙 _
  mul : ∀ i g h, a i (g * h) = a i g ≫ a i h
  compat : ∀ {i k : Chart O} (f : i ⟶ k) g, D.r f ≫ a i g = a k g ≫ D.r f
  aux : ∀ i g, D.j i ≫ a i g =
    (σ g).asIso.hom.appLE _ _ (stable σ deck i.S g) ≫ D.j i

namespace Deck

variable {D σ deck} (A : Deck D σ deck) [IsAffineHom d] (cov : ∀ x : X, ∃ i, x ∈ O i)

def trans (g : G) : (D.glue cov).functor ⟶ (D.glue cov).functor where
  app i := Spec.map (A.a i g)
  naturality {i k} f := by
    change Spec.map (D.r f) ≫ Spec.map (A.a k g) = Spec.map (A.a i g) ≫ Spec.map (D.r f)
    rw [← Spec.map_comp, ← Spec.map_comp, A.compat]

def move (g : G) : D.total cov ⟶ D.total cov := colimMap (A.trans cov g)

theorem incl_move (i : Chart O) (g : G) :
    D.incl cov i ≫ A.move cov g = Spec.map (A.a i g) ≫ D.incl cov i :=
  ι_colimMap (A.trans cov g) i

def endomorphisms : G →* End (D.total cov) where
  toFun g := .of (A.move cov g)
  map_one' := by
    apply CategoryTheory.End.ext
    apply D.ext cov
    intro i
    change D.incl cov i ≫ A.move cov 1 = D.incl cov i ≫ 𝟙 _
    rw [A.incl_move, A.one, Spec.map_id, Category.id_comp, Category.comp_id]
  map_mul' g h := by
    apply CategoryTheory.End.ext
    apply D.ext cov
    intro i
    change D.incl cov i ≫ A.move cov (g * h) = D.incl cov i ≫ A.move cov h ≫ A.move cov g
    rw [A.incl_move, A.mul, Spec.map_comp, ← Category.assoc (D.incl cov i),
      A.incl_move, Category.assoc, Category.assoc, A.incl_move]

def action : G →* Aut (D.total cov) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (A.endomorphisms cov).toHomUnits

theorem incl_action (i : Chart O) (g : G) :
    D.incl cov i ≫ (A.action cov g).asIso.hom = Spec.map (A.a i g) ≫ D.incl cov i :=
  A.incl_move cov i g

theorem equivariant (g : G) :
    (A.action cov g).asIso.hom ≫ D.aux cov = D.aux cov ≫ (σ g).asIso.hom := by
  apply D.ext cov
  intro i
  rw [← Category.assoc, A.incl_action, Category.assoc, D.incl_aux,
    ← Category.assoc (D.incl cov i), D.incl_aux, ← Spec.map_comp_assoc,
    A.aux, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec _ (i.aff.preimage d) (i.aff.preimage d), Category.assoc]

theorem over (g : G) :
    (A.action cov g).asIso.hom ≫ D.proj cov = D.proj cov := by
  rw [← D.aux_base, ← Category.assoc, A.equivariant, Category.assoc, deck]

end Deck
end Liu1912.Cartan.Based.PairGlue
