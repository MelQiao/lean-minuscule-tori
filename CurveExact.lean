module

public import CurveCompatibility

/-! Exactness on the divisor group of the actual geometric fibre.
The ramified assertion takes the target presentation and its transfer
as input. The ordinary assertion still has the coordinate target. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveTransfer
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic FreeAbelianGroup CurveQuotient
open scoped Pointwise

section
variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {E : Type} [CommRing E] [Algebra K E]
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  {s : G} {b : Branch T}
  (H : Reflected ρ f hf (Fin n) y π d dc s) (hs : ∀ j, s • j = b.s j)
  (M : Presentation ρ f hf (Fin n) y dc K E)
  [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
  (w : ∀ z : Points (toBase ρ f hf (Fin n)) (f y), completedAt z.val ≃+* O)
  {R : Type} [CommRing R] [Algebra K R] (W : Weil R E)
  (S : Source b R)
  (hS : ∀ j, S.split (mon _ (FreeAbelianGroup.of j)) = (W.coordinate (M.σ j)).val)

include H hs hS in
set_option maxHeartbeats 1000000 in
theorem conditional_bridge {A D : Type} [CommRing A] [Algebra K A] [AddCommGroup D]
    {T₀ : AffineTorus b A D} (φ : Transfer T₀ S) (fr : Frame T b.s) :
    ∃! ψ : Words (Points (toBase ρ f hf (Fin n)) (f y)) →+ (D ⧸ T₀.integral),
      (∀ q, ψ (CurveFibre.valuation M.e w (W.points q)) =
        QuotientAddGroup.mk' T₀.integral (φ.onPoints q)) ∧
      Function.Surjective ψ ∧ ψ.ker = T.data.rel.map (CurveQuotient.divisor ρ f hf y rfl) := by
  obtain ⟨p, hp, _⟩ := φ.exists_unique
  have hpt := (Presentation.induces_iff H hs M w W S hS φ p).mp hp
  obtain ⟨hps, hpk⟩ := φ.exactness fr p hp
  let e := (equivOfEquiv (H.points b hs)).symm
  let ψ := p.comp e.toAddMonoidHom
  refine ⟨ψ, ⟨hpt, hps.comp e.surjective, ?_⟩, ?_⟩
  · apply SetLike.ext
    intro z
    change e z ∈ p.ker ↔ _
    rw [hpk]
    constructor
    · rintro ⟨m, hm, he⟩
      exact ⟨m, hm, e.injective ((H.divisors b hs m).trans he)⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m, hm, (H.divisors b hs m).symm⟩
  · intro g hg
    apply AddMonoidHom.ext
    intro z
    obtain ⟨q, rfl⟩ := ((valuation_onto M.e w).comp W.points.surjective) z
    exact (hg.1 q).trans (hpt q).symm

end

section
variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {E : Type} [CommRing E] [Algebra L E]
  {n r : ℕ} [NeZero n] {k : ℤ} (T : Table n r k) [MulAction G (Fin n)]
  (H : Ordinary ρ f hf (Fin n) y π d dc)
  (M : Presentation ρ f hf (Fin n) y dc L E)
  [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
  (w : ∀ z : Points (toBase ρ f hf (Fin n)) (f y), completedAt z.val ≃+* O)

def canonical_tuple (a : Eˣ) (j : Fin n) : Quadratic.U :=
  Additive.ofMul (Units.map (M.σ j).toRingHom.toMonoidHom a)

include H in
set_option maxHeartbeats 1000000 in
theorem ordinary_bridge {s : Fin n → Fin n} (fr : Frame T s) :
    ∃! ψ : Words (Points (toBase ρ f hf (Fin n)) (f y)) →+ Unramified.Q disc T,
      (∀ a, ψ (CurveFibre.valuation M.e w a) = QuotientAddGroup.mk'
        (Unramified.orders disc T).ker (Unramified.product T (canonical_tuple M a))) ∧
      Function.Surjective ψ ∧ ψ.ker = T.data.rel.map (CurveQuotient.divisor ρ f hf y rfl) := by
  let e := (equivOfEquiv H.points).symm
  let ψ := (Unramified.psi disc T).comp e.toAddMonoidHom
  have he (a : Eˣ) : e (CurveFibre.valuation M.e w a) = ∑ j, ord (canonical_tuple M a j) • of j := by
    apply (equivFinsupp _).injective
    ext j
    change toFinsupp ((equivOfEquiv H.points).symm (CurveFibre.valuation M.e w a)) j =
      toFinsupp _ j
    rw [reindex_coeff, map_sum]
    have ho : ord (canonical_tuple M a j) =
        toFinsupp (CurveFibre.valuation M.e w a) (H.points j) := M.ordinary_order w H a j
    simpa [map_zsmul, toFinsupp_of, Finsupp.single_apply] using ho.symm
  have hpt (a : Eˣ) : ψ (CurveFibre.valuation M.e w a) = QuotientAddGroup.mk'
      (Unramified.orders disc T).ker (Unramified.product T (canonical_tuple M a)) := by
    change Unramified.psi disc T (e _) = _
    rw [he]
    exact Unramified.descent disc T _
  refine ⟨ψ, ⟨hpt, (Unramified.surjective disc fr).comp e.surjective, ?_⟩, ?_⟩
  · apply SetLike.ext
    intro z
    change e z ∈ (Unramified.psi disc T).ker ↔ _
    rw [Unramified.kernel]
    constructor
    · intro h
      exact ⟨e z, h, e.injective (H.divisors (e z))⟩
    · rintro ⟨m, hm, rfl⟩
      exact (show e (CurveQuotient.divisor ρ f hf y rfl m) = m from H.divisors m).symm ▸ hm
  · intro g hg
    apply AddMonoidHom.ext
    intro z
    obtain ⟨a, rfl⟩ := valuation_onto M.e w z
    exact (hg.1 a).trans (hpt a).symm

end

end Liu1912.CurveTransfer
