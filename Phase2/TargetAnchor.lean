module

public import TargetLetter
public import TargetCharts

/-! Fix the original generic arrow independently of the chart.
Testing its effect on one generic basis cocharacter suffices to
determine all single-coordinate specializations at an ordinary point. -/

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
local notation "Z₀" => (quotient ρ f hf (Fin n))
local notation "l₀" => (toBase ρ f hf (Fin n))
local notation "E₀" => (Scheme.functionField Z₀)

variable [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n))]
  {S : Type} [CommRing S] [Algebra X.functionField S] (μ : A →ₐ[X.functionField] S)

def genericSheet (j : Fin n) :
    letI := (genericPull l₀).toAlgebra
    E₀ →ₐ[F₀] H₀ := by
  have := label_surjective ρ f hf j
  let _ := (genericPull l₀).toAlgebra
  refine ⟨genericPull (label ρ f hf j), fun z => ?_⟩
  rw [agree]
  exact DFunLike.congr_fun (generic_triangle _ _ _ (label_toBase ρ f hf j)) z

/-- On the generic fibre ONLY, the pullback μ of the given arrow sends
one prescribed basis cocharacter to ζ ∘ λᵢ. The coordinate test for δ
uses the source universal unit and has no reference to μ or the target. -/
def SendsOne :
    letI := (genericPull l₀).toAlgebra
    CurveWeilBase.Model F₀ S E₀ → Fin n → Prop :=
  letI := (genericPull l₀).toAlgebra
  fun W i => ∃ δ : H₀ ⊗[F₀] S →ₐ[H₀] AddMonoidAlgebra H₀ ℤ,
    BasisAxis W δ (genericSheet ρ f hf agree) i ∧ ∀ a,
      δ (1 ⊗ₜ[F₀] μ a) = Target.atLabel J.split (labelled c h i) a

variable [Algebra X.functionField L] (v : Y.functionField →ₐ[X.functionField] L)

def movedEmbedding (g : H) : H₀ →ₐ[F₀] L :=
  ⟨v.toRingHom.comp (genericPull (ρ g).asIso.hom), fun z => by
    rw [agree]
    have he := DFunLike.congr_fun (generic_triangle _ _ _ (hf g)) z
    rw [RingHom.comp_apply] at he
    change v (genericPull (ρ g).asIso.hom (genericPull f z)) = _
    rw [he, ← agree, v.commutes]⟩

omit [NeZero n] in
theorem sheet_move (g : H) (j : Fin n) (x : E₀) :
    movedEmbedding ρ f hf agree v g (genericSheet ρ f hf agree (g • j) x) =
      v (genericSheet ρ f hf agree j x) :=
  DFunLike.congr_fun (generic_label_move ρ f hf v.toRingHom g j) x

variable (law : ByLabel ρ f hf J.split (labelled c h))
  [IsLocallyNoetherian Y] {y : Y} {dc : completedAt y ≃+* O}
  (hv : v.toRingHom = expansion dc) {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O}
  (D : Ordinary ρ f hf (Fin n) y π d dc)

include law hv D in
omit [IsCocomm X.functionField A] in
theorem single_image :
    letI := (genericPull l₀).toAlgebra
    ∀ (W : CurveWeilBase.Model F₀ S E₀) (i : Fin n),
      SendsOne c h ρ f hf agree C J μ W i →
      ∀ P₀ : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀),
      Generic f ρ hf y L dc P₀ →
      ∀ (j : Fin n) (q : S →ₐ[F₀] L) (z : U),
      P₀.σ j (weilUnit W q).val = z.toMul.val →
      (∀ k, k ≠ j → P₀.σ k (weilUnit W q).val = 1) →
      ∀ a, q (μ a) = atUnit z (AddMonoidAlgebra.mapRingHom ℤ v.toRingHom
        (Target.atLabel J.split (labelled c h j) a)) := by
  let _ := (genericPull l₀).toAlgebra
  rintro W i ⟨δ, basis, sends⟩ P₀ hP j q z main rest a
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H j i
  subst i
  let w := movedEmbedding ρ f hf agree v g
  have read (k : Fin n) (l : L) (x : E₀) :
      P₀.σ k (l ⊗ₜ[F₀] x) = l * w (genericSheet ρ f hf agree (g • k) x) := by
    rw [show w = movedEmbedding ρ f hf agree v g from rfl, sheet_move]
    have := label_surjective ρ f hf k
    have he := hP k l x
    rw [← hv] at he
    exact he
  have hq := single_representative W δ w z _ _ basis P₀.σ (fun a => P₀.ordinary_ext D a)
    j (g • ·) (fun k => (MulAction.injective g).eq_iff) read q main rest
  rw [hq]
  change atUnit z (AddMonoidAlgebra.mapRingHom ℤ w.toRingHom (δ (1 ⊗ₜ[F₀] μ a))) = _
  rw [sends]
  exact congrArg (atUnit z) (by_label_move ρ f hf J.split (labelled c h) law v.toRingHom g j a)

end Liu1912.Cartan.Based.Xmin
