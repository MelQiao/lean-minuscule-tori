module

public import SheetOrders
public import DiscInvariants

/-! The split fibre of Liu v3, p. 384. Here the base field itself is L.
Use the Weil restriction's point functor at L, before passing to divisors. -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace Nonbranch
open Quadratic LocalFactors FreeAbelianGroup TensorProduct

variable {A : Type} [Field A] [Algebra L A] (i : A →ₐ[L] L)

/-- A sheet defined over the base field forces the corresponding field factor
to be the base field. The inverse is the original structure map. -/
def factorEquiv : A ≃ₐ[L] L :=
  AlgEquiv.ofBijective i ⟨i.injective, fun x => ⟨algebraMap L A x, i.commutes x⟩⟩

theorem factorEquiv_symm (x : L) : (factorEquiv i).symm x = algebraMap L A x := by
  apply (factorEquiv i).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (i.commutes x).symm

def fromDisc (A : Type) [Field A] [Algebra L A] : O →+* A :=
  (algebraMap L A).comp (HahnSeries.ofPowerSeries ℤ ℂ)

theorem integral_iff (x : A) : (fromDisc A).IsIntegralElem x ↔ 0 ≤ (i x).order := by
  have h : i.toRingHom.comp (fromDisc A) = algebraMap O L :=
    RingHom.ext fun f => i.commutes (f : L)
  rw [← RingHom.IsIntegralElem.map_iff i.injective, h]
  exact (IsIntegrallyClosed.isIntegral_iff (R := O) (x := i x)).trans (coe_iff_order_nonneg _)

def pull : Additive Aˣ ≃+ U := MulEquiv.toAdditive (Units.mapEquiv (factorEquiv i).toMulEquiv)

def splitOrder : Order A where
  val := ord.comp (pull i).toAddMonoidHom
  parameter := ⟨(pull i).symm u, by
    change ord (pull i ((pull i).symm u)) = 1
    rw [AddEquiv.apply_symm_apply]
    exact disc.uniformizer⟩

/-- Nonnegative elements of the geometric order must be regular on the
normalization. This one direction suffices, since both orders are normalized. -/
def IntegralOrder (v : Order A) : Prop :=
  ∀ a, 0 ≤ v.val a → (fromDisc A).IsIntegralElem a.toMul.val

theorem splitOrder_integral : IntegralOrder (splitOrder i) :=
  fun _ h => (integral_iff i _).mpr h

theorem pull_order (v : Order A) (hv : IntegralOrder v) (a : Additive Aˣ) :
    ord (pull i a) = v.val a := by
  obtain ⟨e, he, h⟩ := scales v.val (splitOrder i).val v.parameter
    (fun x hx => (integral_iff i _).mp (hv x hx))
  have h1 : e ∣ 1 := by
    obtain ⟨x, hx⟩ := (splitOrder i).parameter
    exact ⟨v.val x, hx.symm.trans (h x)⟩
  change (splitOrder i).val a = _
  rw [h, Int.eq_one_of_dvd_one he h1, one_mul]

variable {E : Type} [CommRing E] [Algebra L E]

/-- (Res E/L Gm)(L) = (E ⊗[L] L)ˣ. -/
def points : (E ⊗[L] L)ˣ ≃* Eˣ := Units.mapEquiv (Algebra.TensorProduct.rid L L E).toMulEquiv

/-- Apply a sheet on the first tensor factor. -/
def projection (s : E →ₐ[L] L) : E ⊗[L] L →ₐ[L] L :=
  (Algebra.TensorProduct.rid L L L).toAlgHom.comp
    (Algebra.TensorProduct.map s (AlgHom.id L L))

theorem evaluation (s : E →ₐ[L] L) (a : (E ⊗[L] L)ˣ) :
    projection s a.val = s (points a).val := by
  suffices ∀ z : E ⊗[L] L, projection s z = s (Algebra.TensorProduct.rid L L E z) from this a.val
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add]
  | tmul x r =>
    rw [projection, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul,
      map_smul]
    rfl

variable {n : ℕ} {Y : Type} {F : Y → Type} [∀ y, Field (F y)] [∀ y, Algebra L (F y)]
variable (l : Fin n ≃ Y) (inc : ∀ y, F y →ₐ[L] L)

def sheet (j : Fin n) : (∀ y, F y) →ₐ[L] L :=
  (inc (l j)).comp (Pi.evalAlgHom L F (l j))

def project (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n) : U :=
  Additive.ofMul (Units.map (projection (sheet l inc j)).toRingHom.toMonoidHom a)

theorem project_eq (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n) :
    project l inc a j = pull (inc (l j)) (component (points a) (l j)) :=
  Additive.ext (Units.ext (evaluation (sheet l inc j) a))

theorem project_bijective : Function.Bijective (project l inc) := by
  let e : ((∀ y, F y) ⊗[L] L)ˣ ≃ (Fin n → U) :=
    points.toEquiv.trans <| MulEquiv.piUnits.toEquiv.trans <|
      (Equiv.piCongrRight (fun y => (Additive.ofMul.trans (pull (inc y)).toEquiv))).trans
        (Equiv.arrowCongr l.symm (Equiv.refl U))
  have h : project l inc = e := funext fun a => funext fun j => project_eq l inc a j
  rw [h]
  exact e.bijective

variable (v : ∀ y, Order (F y)) (hv : ∀ y, IntegralOrder (v y))

def div (a : ((∀ y, F y) ⊗[L] L)ˣ) : Words (Fin n) := divisorOn v l (points a)

theorem all_divisors : Function.Surjective (div l v) :=
  (divisor_onto v l).comp points.surjective

include hv in
theorem project_order (a : ((∀ y, F y) ⊗[L] L)ˣ) (j : Fin n) :
    ord (project l inc a j) = toFinsupp (div l v a) j := by
  rw [project_eq, div, LocalFactors.coeff, pull_order _ _ (hv _)]

include hv in
theorem divisor_eq (a : ((∀ y, F y) ⊗[L] L)ˣ) :
    div l v a = ∑ j, ord (project l inc a j) • of j := by
  apply (equivFinsupp _).injective
  ext j
  change toFinsupp (div l v a) j = toFinsupp _ j
  rw [← project_order l inc v hv, map_sum]
  simp [map_zsmul, toFinsupp_of, Finsupp.single_apply]

variable {r : ℕ} [NeZero n] {k : ℤ} (B : Table n r k)

include hv in
theorem descent (a : ((∀ y, F y) ⊗[L] L)ˣ) :
    Unramified.psi disc B (div l v a) =
      QuotientAddGroup.mk' (Unramified.orders disc B).ker (Unramified.product B (project l inc a)) := by
  rw [divisor_eq l inc v hv]
  exact Unramified.descent disc B _

/-- The point map is onto before taking the quotient by integral points. -/
theorem product_surjective {s : Fin n → Fin n} (fr : Frame B s) :
    Function.Surjective (fun a => Unramified.product B (project l inc a)) := by
  intro t
  obtain ⟨a, ha⟩ := (project_bijective l inc).surjective (fun j => t (fr.project j))
  exact ⟨a, (congrArg (Unramified.product B) ha).trans (Unramified.section_product fr t)⟩

include hv in
/-- Any map induced by these projections on representatives is the model map. -/
theorem unique (ψ : Words (Fin n) →+ Unramified.Q disc B)
    (h : ∀ a, ψ (div l v a) =
      QuotientAddGroup.mk' (Unramified.orders disc B).ker (Unramified.product B (project l inc a))) :
    ψ = Unramified.psi disc B := by
  apply AddMonoidHom.ext
  intro d
  obtain ⟨a, rfl⟩ := all_divisors l v d
  exact (h a).trans (descent l inc v hv B a).symm

end Nonbranch
end Liu1912
