module

public import PhaseThree

/-! Regression test. At a branched point take both roots of a fixed
parameter. Two distinct upper charts must give literally equal maps
on every divisor with the same valuation ring. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase Curve
open CurveFibre
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked)
  (he : ∃ δ : Δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
  [Finite (GroupOf η)] {X Y : Scheme.{0}}
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (ρ : GroupOf η →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
variable {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  {S : Type} [CommRing S] [Algebra X.functionField S]
  (W : WeilModel η c h he ρ f hf S) (μ : A →ₐ[X.functionField] S)
  (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (U : X.Opens)
variable [Algebra X.functionField Y.functionField]
  (J : C.Normalization Y.functionField (P.rootSpan ℤ)) (spanP : Function.Surjective (value P))

attribute [local instance 80] groupOver

theorem same_map_both_signs (y : Y) (hu : f y ∉ U) (t : completedAt (f y))
    (ht : Irreducible t)
    (localResult : AtParameter η c h he ρ f hf C J W μ spanP π U (f y) t)
    (choices : ChoiceLaw η c h he ρ f hf C W μ π U (f y)) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    ∃ (d : completedAt (f y) ≃+* O) (u : completedAt y) (v w : completedAt y ≃+* O),
      ComplexDisc π (f y) d ∧ d t = PowerSeries.X ∧
      completedPull f (rfl : f y = f y) t = u ^ 2 ∧ u ≠ -u ∧
      ComplexDisc (f ≫ π) y v ∧ ComplexDisc (f ≫ π) y w ∧
      v u = PowerSeries.X ∧ w (-u) = PowerSeries.X ∧ v ≠ w ∧
      letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
      ∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω]
        [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
        (Bv : ValuationSubring Ω), Dominates Bv →
        (∃ ψ, Realizes (D := K) η c h he ρ f hf C W μ v Bv ψ) ∧
        (∃ ψ, Realizes (D := K) η c h he ρ f hf C W μ w Bv ψ) ∧
        ∀ ψ ψ', Realizes (D := K) η c h he ρ f hf C W μ v Bv ψ →
          Realizes (D := K) η c h he ρ f hf C W μ w Bv ψ' → ψ = ψ' := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨d, ⟨hd, hdt, above⟩, _⟩ := localResult
  obtain ⟨⟨u, sq⟩, _, ⟨_, _, _, _, _, both⟩, _⟩ := (above y rfl).2 hu
  have negSq : completedPull f (rfl : f y = f y) t = (-u) ^ 2 := by rw [neg_sq, sq]
  obtain ⟨_, ne, _, v, ⟨hv, hvu, _⟩, _⟩ := both u sq
  obtain ⟨_, _, _, w, ⟨hw, hwu, _⟩, _⟩ := both (-u) negSq
  have diff : v ≠ w := by
    rintro rfl
    exact ne (v.injective (hvu.trans hwu.symm))
  refine ⟨d, u, v, w, hd, hdt, sq, ne, hv, hw, hvu, hwu, diff, ?_⟩
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  intro Ω _ _ _ _ Bv hB
  have ch := ((choices y rfl y rfl).2 t t ht ht d d v w hd hdt hd hdt hv hw).2
    hu u (-u) sq negSq hvu hwu Bv Bv hB hB
  obtain ⟨ψ, hψ, uniq, ψ', hψ', uniq', _, q, ⟨pt, div⟩, _⟩ := ch
  refine ⟨⟨ψ, hψ⟩, ⟨ψ', hψ'⟩, ?_⟩
  intro a b ha hb
  rw [uniq a ha, uniq' b hb]
  have fixed (p : C.Local K) : movePoint C (substitution d d evenField) p = p := by
    apply Additive.ext
    apply Subtype.ext
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    exact (move_ambient C _ p a).trans (substitution_self d evenField _)
  apply AddMonoidHom.ext
  intro i
  have h : q (ψ i) = ψ' i := div i
  rw [← h]
  obtain ⟨p, hp⟩ := QuotientAddGroup.mk'_surjective (C.neutral K Bv) (ψ i)
  change C.classOf K Bv p = ψ i at hp
  rw [← hp, pt, fixed]

end Liu1912.Cartan.Based.Xmin
