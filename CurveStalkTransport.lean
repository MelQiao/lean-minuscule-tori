module

public import CurveSpecOpen
public import CurveTransport

/-! Functoriality of completed stalks and transport along open immersions. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory

theorem pull_comp {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (l : Z ⟶ X)
    (e : g ≫ f = l) {x : X} {y : Y} {z : Z} (hf : f y = x) (hg : g z = y) (hl : l z = x) :
    (completedPull g hg).comp (completedPull f hf) = completedPull l hl := by
  subst l
  cases hf
  cases hg
  unfold completedPull
  apply FormalMap.compose
  intro a
  rw [CurveSpec.pointPull_self, CurveSpec.pointPull_self]
  exact DFunLike.congr_fun ((CurveSpec.pointPull_self (g ≫ f) z).trans
    (CommRingCat.hom_ext_iff.mp (Scheme.Hom.stalkMap_comp g f z))).symm a

variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsOpenImmersion i] {x : X} {y : Y}

/-- Pullback along a pointed open immersion identifies the two completed local rings. -/
def openPull (hi : i y = x) : completedAt x ≃+* completedAt y :=
  CurveSpec.completedIso (S := X) (T := Y) (s := x) (t := y)
    (X.presheaf.stalkCongr (.of_eq hi.symm) ≪≫ asIso (i.stalkMap y))

theorem openPull_eq (hi : i y = x) :
    (openPull i hi).toRingHom = completedPull i hi := rfl

theorem toAmbient_pull {V : Y.Opens} (y : V) (a : completedAt y.val) :
    CurveSpec.toAmbient y (completedPull V.ι (show V.ι y = y.val from rfl) a) = a := by
  have : IsLocalRing (V.toScheme.presheaf.stalk y) := V.toScheme.toLocallyRingedSpace.isLocalRing y
  have h : pointPull V.ι (show V.ι y = y.val from rfl) = (V.stalkIso y).inv.hom :=
    (CurveSpec.pointPull_self V.ι y).trans (CommRingCat.hom_ext_iff.mp (V.stalkIso_inv y).symm)
  simp only [completedPull, h]
  exact CurveSpec.local_leftInverse (V.stalkIso y).commRingCatIsoToRingEquiv.symm a

end Liu1912.CurveScheme
