module

public import CurveEtaleChoice
public import CurveStalkIndex

/-! The map to the diagram curve uses exactly the same substitution
as the map to the base. The punctured point lands on the sheet
specified by the preliminary choice on p. 383. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Quadratic CurveSpec
open IsLocalRing

variable {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {p : Z ⟶ X}
    {x : X} {z : Z} {hz : p z = x} {d : completedAt x ≃+* O} {dz : completedAt z ≃+* O}

variable {Y V : Scheme.{0}} {f : Y ⟶ X} {y : Y}
    {aux : Y ⟶ Z} {dc : completedAt y ≃+* O} {i : V ⟶ Y} {proj : V ⟶ Z}
    (A : EtaleChoice π p hz d dz) (base : aux ≫ p = f) (hy : f y = x) (ea : aux y = z)

include A base in
theorem EtaleChoice.factor {r : O →+* O}
    (pull : ∀ a, dc (completedPull f hy a) = r (d a)) :
    ∀ b, dc (completedPull aux ea b) = r (dz b) := by
  intro b
  obtain ⟨a, rfl⟩ := A.bijective.2 b
  rw [← RingHom.comp_apply, pull_comp p aux f base hz ea hy, pull, A.pull]

include A base in
theorem EtaleChoice.ramified
    (pull : ∀ a, dc (completedPull f hy a) = discBaseChange (d a)) :
    (∀ b, dc (completedPull aux ea b) = discBaseChange (dz b)) ∧
    formalDisc dc ≫ aux = Spec.map (CommRingCat.ofHom discBaseChange) ≫ formalDisc dz ∧
    puncturedDisc dc ≫ aux = CurveSpec.base K L ≫ basePoint dz ∧
    ∀ (_ : i ≫ aux = proj) (j : space L ⟶ V), j ≫ i = puncturedDisc dc →
      j ≫ proj = CurveSpec.base K L ≫ basePoint dz := by
  have e := A.factor base hy ea pull
  have eq : puncturedDisc dc ≫ aux = CurveSpec.base K L ≫ basePoint dz := by
    rw [basePoint_pull]
    exact puncturedDisc_map aux ea dz dc discBaseChange e baseChange coe_discBaseChange
  exact ⟨e, formalDisc_map aux ea dz dc _ e, eq,
    fun h j hj => by rw [← h, ← Category.assoc, hj, eq]⟩

include A base in
theorem EtaleChoice.ordinary
    (pull : ∀ a, dc (completedPull f hy a) = d a) :
    (∀ b, dc (completedPull aux ea b) = dz b) ∧
    formalDisc dc ≫ aux = formalDisc dz ∧ puncturedDisc dc ≫ aux = puncturedDisc dz ∧
    ∀ (_ : i ≫ aux = proj) (j : space O ⟶ V), j ≫ i = formalDisc dc →
      j ≫ proj = formalDisc dz := by
  have e := A.factor base hy ea (r := RingHom.id O) pull
  have eq := formalDisc_map aux ea dz dc _ e
  have h : formalDisc dc ≫ aux = formalDisc dz :=
    eq.trans ((congrArg (· ≫ formalDisc dz) (Spec.map_id (.of O))).trans (Category.id_comp _))
  exact ⟨e, h, by rw [puncturedDisc, Category.assoc, h]; rfl,
    fun q j hj => by rw [← q, ← Category.assoc, hj, h]⟩

end Liu1912.CurveScheme

