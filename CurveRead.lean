module

public import CurveOrders

/-! A comparison with the meromorphic functions on the actual fibre.
It must agree with geometric pullback for every regular function. These
identities force the projections even on fractions with arbitrary poles. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic FreeAbelianGroup
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {y : Y} {π : X ⟶ Spec (.of ℂ)}
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {F E : Type} [Field F] [Algebra F L] [CommRing E] [Algebra F E]

local notation "l" => (toBase ρ f hf I)

structure Presentation (ρ : G →* Aut Y) (f : Y ⟶ X) [IsAffineHom f]
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (I : Type) [MulAction G I] [Finite I]
    (y : Y) (dc : completedAt y ≃+* O)
    (F E : Type) [Field F] [Algebra F L] [CommRing E] [Algebra F E] where
  e : E ≃+* Meromorphic (toBase ρ f hf I) (f y)
  σ : I → E →ₐ[F] L
  pull : ∀ j a, σ j (e.symm (regular (toBase ρ f hf I) (f y) a)) = (dc (read ρ f hf y j a) : L)

variable (P : Presentation ρ f hf I y dc F E) {s : G}

def Presentation.localRead (P : Presentation ρ f hf I y dc F E) (j : I) :
    Meromorphic l (f y) →+* L :=
  (P.σ j).toRingHom.comp P.e.symm.toRingHom

theorem Presentation.localRead_regular (j : I) (a : Functions l (f y)) :
    P.localRead j (regular l (f y) a) = (dc (read ρ f hf y j a) : L) :=
  P.pull j a

theorem Presentation.localRead_apply (j : I) (a : E) :
    P.localRead j (P.e a) = P.σ j a :=
  congrArg (P.σ j) (P.e.symm_apply_apply _)

theorem Presentation.localRead_unique {F' E' : Type} [Field F'] [Algebra F' L]
    [CommRing E'] [Algebra F' E'] (Q : Presentation ρ f hf I y dc F' E') (j : I) :
    P.localRead j = Q.localRead j := by
  apply regular_ext l (f y)
  intro a
  rw [P.localRead_regular, Q.localRead_regular]

/-- The ring map on a label is a genuine one-point projection followed
by the indicated substitution. -/
theorem Presentation.local_map (j : I) {low up : O →+* O} (A : TwoMaps ρ f hf y j π d dc low up)
    (τ : L →+* L) (hτ : ∀ a : O, (up a : L) = τ (a : L)) :
    ∃ v : completedAt (atLabel ρ f hf y j).val ≃+* O,
      ComplexDisc (l ≫ π) (atLabel ρ f hf y j).val v ∧
      (∀ z, v (completedPull l (label_over ρ f hf y j) z) = low (d z)) ∧
      P.localRead j = τ.comp (series (atLabel ρ f hf y j) v) := by
  obtain ⟨v, hv, he, hu⟩ := A
  refine ⟨v, hv, he, regular_ext _ _ ?_⟩
  intro a
  have h : dc (read ρ f hf y j a) = up (v (a (atLabel ρ f hf y j))) :=
    (congrArg dc (read_eq j a)).trans (hu _)
  exact (P.localRead_regular j a).trans ((congrArg (HahnSeries.ofPowerSeries ℤ ℂ) h).trans
    ((hτ _).trans (congrArg τ (series_regular (atLabel ρ f hf y j) v a).symm)))

theorem Presentation.conjugate (H : Reflected ρ f hf I y π d dc s) (j : I) (a : E) :
    P.σ (s • j) a = twist (P.σ j a) := by
  have he : P.localRead (s • j) = twistEquiv.toRingHom.comp (P.localRead j) := by
    apply regular_ext l (f y)
    intro r
    rw [P.localRead_regular, H.conjugate, coe_discTwist, RingHom.comp_apply, P.localRead_regular]
    rfl
  rw [← P.localRead_apply (s • j), he, RingHom.comp_apply, P.localRead_apply]
  rfl


theorem Presentation.agree_at (j : I) {low up : O →+* O} (A : TwoMaps ρ f hf y j π d dc low up)
    (τ : L →+* L) (hτ : ∀ a : O, (up a : L) = τ (a : L))
    (a b : E) (he : P.σ j a = P.σ j b) :
    P.e a (atLabel ρ f hf y j) = P.e b (atLabel ρ f hf y j) := by
  obtain ⟨v, _, _, hv⟩ := P.local_map j A τ hτ
  rw [← P.localRead_apply, ← P.localRead_apply, hv, RingHom.comp_apply, RingHom.comp_apply] at he
  exact (IsFractionRing.ringEquivOfRingEquiv
    (K := FractionRing (completedAt (atLabel ρ f hf y j).val)) (L := L) v).injective
      (τ.injective he)

theorem Presentation.ramified_ext (H : Reflected ρ f hf I y π d dc s)
    {a b : E} (h : ∀ j, P.σ j a = P.σ j b) : a = b := by
  apply P.e.injective
  funext z
  obtain ⟨j, rfl⟩ := H.onto z
  by_cases hj : s • j = j
  · exact P.agree_at j (H.fixed j hj) baseChange coe_discBaseChange a b (h j)
  · exact P.agree_at j (H.moved j hj) (RingHom.id _) (fun _ => rfl) a b (h j)

theorem Presentation.ordinary_ext (H : Ordinary ρ f hf I y π d dc)
    {a b : E} (h : ∀ j, P.σ j a = P.σ j b) : a = b := by
  apply P.e.injective
  funext z
  obtain ⟨j, rfl⟩ := H.bijective.2 z
  exact P.agree_at j (H.maps j) (RingHom.id _) (fun _ => rfl) a b (h j)

theorem Presentation.unique (Q : Presentation ρ f hf I y dc F E)
    (h : ∀ j, P.σ j = Q.σ j) (sep : ∀ a b : E, (∀ j, P.σ j a = P.σ j b) → a = b) : P = Q := by
  have hs := funext h
  have he : P.e.symm = Q.e.symm := by
    ext a
    apply sep
    intro j
    have eq := DFunLike.congr_fun (P.localRead_unique Q j) a
    exact eq.trans (DFunLike.congr_fun (h j).symm _)
  have he' : P.e = Q.e := congrArg RingEquiv.symm he
  cases P
  cases Q
  congr


end Liu1912.CurveQuotient
