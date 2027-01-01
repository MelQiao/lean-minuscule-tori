module

public import CompletedFibre
public import ProductPlace
public import Nonbranch

/-! Orders on fraction fields of completed discs, before projecting the Weil restriction. -/

@[expose] public section
noncomputable section
namespace Liu1912.CompletedOrder
open LocalFactors Quadratic HahnSeries

theorem vanish_disc (x : O) : Vanishes upstairs (x : L) ↔ ¬IsUnit x := by
  by_cases h : x = 0
  · subst x
    simp [Vanishes]
  have ne : (x : L) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr h
  let a : U := Additive.ofMul (Units.mk0 _ ne)
  rw [disc_unit_iff h]
  have hn := order_coe_nonneg x
  constructor
  · rintro (e | ⟨w, hw, hp⟩)
    · exact (ne e).elim
    change 0 < w.toMul.val.order at hp
    rw [hw] at hp
    exact hp.ne'
  · intro he
    exact Or.inr ⟨a, rfl, lt_of_le_of_ne hn (Ne.symm he)⟩

variable {D : Type} [CommRing D] (q : Ideal D) [q.IsMaximal]

theorem residue (e : AdicCompletion q D ≃+* O) (x : AdicCompletion q D) :
    Vanishes upstairs (e x : L) ↔ AdicCompletion.evalOneₐ q x = 0 := by
  let _ := Ideal.Quotient.field q
  let f := (AdicCompletion.evalOneₐ q).toRingHom.comp e.symm.toRingHom
  have hm := RingHom.ker_isMaximal_of_surjective f
    ((AdicCompletion.evalOneₐ_surjective q).comp e.symm.surjective)
  rw [vanish_disc]
  change e x ∈ IsLocalRing.maximalIdeal O ↔ _
  rw [← IsLocalRing.eq_maximalIdeal hm, RingHom.mem_ker]
  change AdicCompletion.evalOneₐ q (e.symm (e x)) = 0 ↔ _
  rw [RingEquiv.symm_apply_apply]

def affine (e : AdicCompletion q D ≃+* O) : D →+* L :=
  (ofPowerSeries ℤ ℂ).comp (e.toRingHom.comp (algebraMap D _))

omit [q.IsMaximal] in
theorem affine_injective [IsHausdorff q D] (e : AdicCompletion q D ≃+* O) :
    Function.Injective (affine q e) :=
  ofPowerSeries_injective.comp (e.injective.comp (AdicCompletion.of_injective q D))

theorem affine_centre (e : AdicCompletion q D ≃+* O) (x : D) :
    Vanishes upstairs (affine q e x) ↔ x ∈ q :=
  (residue q e (algebraMap D _ x)).trans Ideal.Quotient.eq_zero_iff_mem

variable {S : Type} [CommRing S] (F : Type) [Field F] [Algebra S F]
  [IsFractionRing S F] (e : S ≃+* O)

def fieldMap : F ≃+* L := IsFractionRing.ringEquivOfRingEquiv e

theorem fieldMap_apply (x : S) : fieldMap F e (algebraMap S F x) = (e x : L) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap e x

def onUnits : Additive Fˣ ≃+ U :=
  MulEquiv.toAdditive (Units.mapEquiv (fieldMap F e).toMulEquiv)

def normalized : Order F where
  val := ord.comp (onUnits F e).toAddMonoidHom
  parameter := ⟨(onUnits F e).symm u, by
    change ord (onUnits F e ((onUnits F e).symm u)) = 1
    rw [AddEquiv.apply_symm_apply]
    exact disc.uniformizer⟩

theorem nonnegative (a : Additive Fˣ) :
    0 ≤ (normalized F e).val a ↔ ∃ x : S, algebraMap S F x = a.toMul.val := by
  change 0 ≤ (fieldMap F e a.toMul.val).order ↔ _
  rw [← coe_iff_order_nonneg]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.symm f, (fieldMap F e).injective ?_⟩
    rwa [fieldMap_apply, RingEquiv.apply_symm_apply]
  · rintro ⟨x, hx⟩
    exact ⟨e x, by rw [← hx, fieldMap_apply]⟩

theorem vanishes (x : F) :
    Vanishes (normalized F e) x ↔ Vanishes upstairs (fieldMap F e x) := by
  constructor
  · rintro (rfl | ⟨a, rfl, ha⟩)
    · exact Or.inl (map_zero _)
    · exact Or.inr ⟨onUnits F e a, rfl, ha⟩
  · rintro (h | ⟨b, hb, hp⟩)
    · exact Or.inl ((fieldMap F e).injective (h.trans (map_zero _).symm))
    obtain ⟨a, rfl⟩ := (onUnits F e).surjective b
    exact Or.inr ⟨a, (fieldMap F e).injective hb, hp⟩

theorem centre [Algebra (AdicCompletion q D) F] [IsFractionRing (AdicCompletion q D) F]
    (d : AdicCompletion q D ≃+* O) (x : AdicCompletion q D) :
    Vanishes (normalized F d) (algebraMap _ F x) ↔ AdicCompletion.evalOneₐ q x = 0 := by
  rw [vanishes, fieldMap_apply, residue]

theorem integral {A : Type} [CommRing A] [Algebra A F] [IsIntegralClosure S A F]
    (d : A →+* O) (β : O →+* F) (h : β.comp d = algebraMap A F)
    (a : Additive Fˣ) (ha : 0 ≤ (normalized F e).val a) : β.IsIntegralElem a.toMul.val := by
  apply RingHom.IsIntegralElem.of_comp (f := d)
  rw [h]
  exact (IsIntegralClosure.isIntegral_iff (A := S)).mpr ((nonnegative F e a).mp ha)

theorem order_unchanged (e' : S ≃+* O) (a : Additive Fˣ) :
    (normalized F e).val a = (normalized F e').val a := by
  let t := e'.symm.trans e
  have h : (discLift t).toRingHom.comp (fieldMap F e').toRingHom = (fieldMap F e).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro x
    change discLift t (fieldMap F e' (algebraMap S F x)) = fieldMap F e (algebraMap S F x)
    rw [fieldMap_apply, fieldMap_apply, discLift_coe]
    simp [t]
  change (fieldMap F e a.toMul.val).order = (fieldMap F e' a.toMul.val).order
  exact (congrArg (fun f : F →+* L => (f a.toMul.val).order) h.symm).trans (order_discLift t _)

end Liu1912.CompletedOrder
