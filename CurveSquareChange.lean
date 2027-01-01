module

public import CurveChange
public import CurveRotation

/-! Transporting a square parameter to another point and changing
the bottom parameter at the same time. The factor is a unit
downstairs, unique for a fixed deck transformation and fixed signs. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Curve Quadratic

theorem base_rescale {R : Type} [CommRing R] (d : R ≃+* O)
    {t t' : R} (ht : Irreducible t) (ht' : Irreducible t') :
    ∃ a : R, IsUnit a ∧ t' = t * a ^ 2 := by
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.associated_of_irreducible O (ht.map d) (ht'.map d)
  obtain ⟨a, ha, eq⟩ := unit_root (by decide : 0 < 2) b.val b.isUnit
  refine ⟨d.symm a, ha.map _, d.injective ?_⟩
  rw [map_mul, map_pow, RingEquiv.apply_symm_apply, eq, hb]

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {x : X} {y z : Y}
    (hy : f y = x) (hz : f z = x) (g : Y ⟶ Y) (hg : g y = z) (hf : g ≫ f = f)
    {d : completedAt x ≃+* O} {dc : completedAt y ≃+* O}
    (h : ∀ a, dc (completedPull f hy a) = discBaseChange (d a))
    {t t' : completedAt x} {u : completedAt y} {v : completedAt z}

include h in
theorem square_injective : Function.Injective (completedPull f hy) := by
  intro a b e
  apply d.injective
  apply discBaseChange_injective
  rw [← h, ← h, e]

def ChangeUnit (f : Y ⟶ X) (hy : f y = x) (g : Y ⟶ Y) (hg : g y = z)
    (u : completedAt y) (v : completedAt z) (a : completedAt x) : Prop :=
  IsUnit a ∧ completedPull g hg v = u * completedPull f hy a

include h hf in
theorem transport_square (ht : Irreducible t) (ht' : Irreducible t')
    (hu : completedPull f hy t = u ^ 2) (hv : completedPull f hz t' = v ^ 2) :
    ∃! a : completedAt x, ChangeUnit f hy g hg u v a ∧ t' = t * a ^ 2 := by
  have dom := dc.injective.isDomain dc.toRingHom
  have inj := square_injective f hy h
  have hn : u ≠ 0 := by
    intro he
    apply ht.ne_zero
    apply inj
    rw [hu, he, zero_pow (by decide : 2 ≠ 0), map_zero]
  obtain ⟨a, ha, ea⟩ := base_rescale d ht ht'
  have eq : completedPull g hg v ^ 2 = (u * completedPull f hy a) ^ 2 := by
    rw [← map_pow, ← hv, ← RingHom.comp_apply, pull_comp f g f hf hz hg hy, ea, map_mul,
      map_pow, hu, mul_pow]
  have ex : ∃ b, ChangeUnit f hy g hg u v b ∧ t' = t * b ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
    · exact ⟨a, ⟨ha, e⟩, ea⟩
    · exact ⟨-a, ⟨ha.neg, by rw [map_neg, mul_neg, e]⟩, by rw [neg_sq, ea]⟩
  obtain ⟨b, eb⟩ := ex
  exact ⟨b, eb, fun c ec => inj (mul_left_cancel₀ hn (ec.1.2.symm.trans eb.1.2))⟩

variable {w : Y} {a b : completedAt x}

theorem ChangeUnit.self (u : completedAt y) :
    ChangeUnit f hy (𝟙 Y) rfl u u 1 :=
  ⟨isUnit_one, by rw [completed_id, map_one, mul_one]⟩

variable {f hy hz g hg}

theorem ChangeUnit.left (r : ChangeUnit f hy g hg u v a) :
    ChangeUnit f hy g hg (-u) v (-a) :=
  ⟨r.1.neg, by rw [map_neg, neg_mul_neg, r.2]⟩

theorem ChangeUnit.right (r : ChangeUnit f hy g hg u v a) :
    ChangeUnit f hy g hg u (-v) (-a) :=
  ⟨r.1.neg, by rw [map_neg, map_neg, mul_neg, r.2]⟩

include hf in
theorem ChangeUnit.comp (r : ChangeUnit f hy g hg u v a)
    {g' : Y ⟶ Y} {hg' : g' z = w} {v' : completedAt w} (q : ChangeUnit f hz g' hg' v v' b) :
    ChangeUnit f hy (g ≫ g') (by rw [Scheme.Hom.comp_apply, hg, hg']) u v' (a * b) := by
  refine ⟨r.1.mul q.1, ?_⟩
  rw [← DFunLike.congr_fun (pull_comp g' g (g ≫ g') rfl hg' hg _) v',
    RingHom.comp_apply, q.2, map_mul, r.2, map_mul, mul_assoc,
    ← RingHom.comp_apply, pull_comp f g f hf hz hg hy]

include h in
theorem ChangeUnit.unique (hu : u ≠ 0) (r : ChangeUnit f hy g hg u v a)
    (q : ChangeUnit f hy g hg u v b) : a = b := by
  have dom := dc.injective.isDomain dc.toRingHom
  exact square_injective f hy h (mul_left_cancel₀ hu (r.2.symm.trans q.2))

theorem ChangeUnit.sign (r : completedPull g hg v = -u) :
    ChangeUnit f hy g hg u v (-1) :=
  ⟨isUnit_one.neg, by rw [map_neg, map_one, mul_neg, mul_one, r]⟩

end Liu1912.CurveScheme
