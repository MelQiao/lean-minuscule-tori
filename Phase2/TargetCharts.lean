module

public import TargetChange
public import TargetResult
public import PhaseOneWeights

/-! The two target comparisons use the field maps of the source
charts. The commutation with scalars and the conjugation equation
are consequences of the completed pullbacks. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Target Quadratic Branch Coalgebra
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal Curve

def labelled (j : Fin n) : P.rootSpan ℤ →+ ℤ :=
  (integralLabels c h j).val.toAddMonoidHom

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {H : Type} [Group H] [Finite H] (ρ : H →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  [MulAction H (Fin n)] [MulAction.IsPretransitive H (Fin n)]
  [Algebra X.functionField Y.functionField]
  (agree : algebraMap X.functionField Y.functionField = genericPull f)
  {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  (J : C.Normalization Y.functionField (P.rootSpan ℤ))

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)

section
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y] {y : Y}
  (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O)

def OrdinaryMatch : Prop :=
  letI := (expansion d).toAlgebra
  ∃ v : H₀ →ₐ[F₀] L, v.toRingHom = expansion dc ∧ OrdinaryTarget c h C J v

def RamifiedMatch (b : Branch T) : Prop :=
  letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
  letI := Algebra.compHom L (algebraMap F₀ K)
  letI : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
  ∃ v : H₀ →ₐ[F₀] L, v.toRingHom = expansion dc ∧ BranchTarget c h spanP C J v b

include agree spanP in
omit [Finite H] [MulAction H (Fin n)] [MulAction.IsPretransitive H (Fin n)]
  [AlgebraicGeometry.IsFinite f] in
theorem ordinary_from_chart (pull : ∀ a, dc (completedPull f rfl a) = d a) :
    OrdinaryMatch c h f C J d dc := by
  let _ := (expansion d).toAlgebra
  let v : H₀ →ₐ[F₀] L := ⟨expansion dc, fun z => by
    rw [agree]
    exact expansion_pull f rfl d dc (RingHom.id L) (fun a => by rw [pull]; rfl) z⟩
  exact ⟨v, rfl, ordinary_target c h spanP C J v⟩

variable [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  (law : ByLabel ρ f hf J.split (labelled c h))

include agree law in
theorem ramified_from_chart (s : H) (hs : (ρ s).asIso.hom y = y) (b : Branch T)
    (hb : ∀ i, s • i = b.s i)
    (pull : ∀ a, dc (completedPull f rfl a) = discBaseChange (d a))
    (inertia : ∀ a, dc (completedPull (ρ s).asIso.hom hs a) = discTwist (dc a)) :
    RamifiedMatch c h spanP f C J d dc b := by
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  let _ := Algebra.compHom L (algebraMap F₀ K)
  have : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
  have point := to_quadratic_point f ρ (f y) d s y rfl hs dc pull inertia
  let v : H₀ →ₐ[F₀] L := ⟨expansion dc, fun z => by rw [agree]; exact point.1 z⟩
  have ha := curve_action ρ f hf J.split (labelled c h) law (rootCharacters c h spanP)
    (fun i x => (character_pairing c h spanP x i).symm) v s b hb point.2
  exact ⟨v, rfl, branch_target c h spanP C J v b ha⟩

end
end Liu1912.Cartan.Based.Xmin
