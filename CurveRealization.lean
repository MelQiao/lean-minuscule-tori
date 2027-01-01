module

public import CurveValuation

/-! The actual divisor is taken on the quotient curve before any
labelled pullback. Compare it to the exact input of Transfer.Induces. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic FreeAbelianGroup
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {y : Y} {π : X ⟶ Spec (.of ℂ)}
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {E : Type} [CommRing E] [Algebra K E]




theorem reindex_coeff {A B : Type} (e : A ≃ B) (m : Words B) (a : A) :
    toFinsupp ((equivOfEquiv e).symm m) a = toFinsupp m (e a) := by
  classical
  change toFinsupp (FreeAbelianGroup.map e.symm m) a = _
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of b =>
    rw [map_of_apply, toFinsupp_of, toFinsupp_of, Finsupp.single_apply, Finsupp.single_apply,
      Equiv.symm_apply_eq]
  | neg m ih => rw [map_neg, map_neg, map_neg, Finsupp.neg_apply, Finsupp.neg_apply, ih]
  | add m n ih ik => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, ih, ik]

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  {s : G} {b : Branch T}
  (H : Reflected ρ f hf (Fin n) y π d dc s) (hs : ∀ j, s • j = b.s j)

variable (M : Presentation ρ f hf (Fin n) y dc K E)
  [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
  (w : ∀ z : Points (toBase ρ f hf (Fin n)) (f y), completedAt z.val ≃+* O)
  {R : Type} [CommRing R] [Algebra K R] (W : Weil R E)
  (S : Source b R)
  (hS : ∀ j, S.split (mon _ (FreeAbelianGroup.of j)) = (W.coordinate (M.σ j)).val)

include hS in
theorem Presentation.pullOrder (q : R →ₐ[K] K) (j : Fin n) :
    ord (S.tuple q j) = b.pullOrder
      ((equivOfEquiv (H.points b hs)).symm (CurveFibre.valuation M.e w (W.points q))) j := by
  have hv : (S.tuple q j).toMul.val = M.σ j (W.points q).val := by
    change Quadratic.extend q (S.split (mon _ (FreeAbelianGroup.of j))) = _
    rw [hS, Weil.evaluation]
  change (S.tuple q j).toMul.val.order = _
  rw [hv, M.reflected_order w H, hs, Branch.pullOrder, reindex_coeff, H.points_proj]

include hS in
theorem Presentation.induced {A D : Type} [CommRing A] [Algebra K A] [AddCommGroup D]
    {T₀ : AffineTorus b A D} (φ : Transfer T₀ S)
    {ψ : b.Div →+ (D ⧸ T₀.integral)} (hψ : φ.Induces ψ) (q : R →ₐ[K] K) :
    ψ ((equivOfEquiv (H.points b hs)).symm (CurveFibre.valuation M.e w (W.points q))) =
      QuotientAddGroup.mk' T₀.integral (φ.onPoints q) :=
  hψ q _ (Presentation.pullOrder H hs M w W S hS q)


end Liu1912.CurveQuotient
