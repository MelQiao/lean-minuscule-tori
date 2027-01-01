module

public import CurveAnySign
public import CurveQuotientProper
public import CurveCoequalizer
public import CurveWeilParameter
public import CurveWeilMove
public import CurveStalkLabels

/-! Liu v3, Construction 19.3(1–2), Lemma 19.4(2), Proposition 19.13,
Step 2. At a branch point the input is its stabilizer with a reflection
in the given action. The quotient, completed maps, Weil coordinates
and orders are conclusions. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient FixedBase Quadratic
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  {f : Y ⟶ X} {ρ : G →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U) (π : X ⟶ Spec (.of ℂ))
  [Smooth π] [IsProper π] [ConnectedSpace X] [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Nonempty V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) (hc : i ≫ f = p ≫ U.ι)
  (τ : G →* Aut V) (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (hl : T.LocalData) (a : Fin r → G) (ha : ∀ i j, a i • j = T.s i j)
  (branch : ∀ y : Y, IsClosed {f y} → f y ∉ U → ∃ s, Table.IsReflection a s ∧ ExactInertia ρ y s)

/-- The quotient, the charts on every fibre with their generic Weil
comparisons, and simultaneous change of parameter, point and label. -/
def SourceComparison [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] (T : Table n r k) : Prop :=
    (∀ j : Fin n, label ρ f hf j ≫ toBase ρ f hf (Fin n) = f ∧
      AlgebraicGeometry.IsFinite (label ρ f hf j) ∧ AlgebraicGeometry.Surjective (label ρ f hf j)) ∧
    (∀ g (j : Fin n), (ρ g).asIso.hom ≫ label ρ f hf (g • j) = label ρ f hf j) ∧
    (∀ (W : Scheme.{0}) (l : Fin n → (Y ⟶ W)), (∀ g j, (ρ g).asIso.hom ≫ l (g • j) = l j) →
      ∃! b : quotient ρ f hf (Fin n) ⟶ W, ∀ j, label ρ f hf j ≫ b = l j) ∧
    AlgebraicGeometry.IsFinite (toBase ρ f hf (Fin n)) ∧
    AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n)) ∧
    (AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n)) ∧
      ConnectedSpace (quotient ρ f hf (Fin n)) ∧ topologicalKrullDim (quotient ρ f hf (Fin n)) = 1 ∧
      Smooth (toBase ρ f hf (Fin n) ≫ π) ∧ IsProper (toBase ρ f hf (Fin n) ≫ π)) ∧
    ∀ x : X, IsClosed {x} → (∃ y, f y = x) ∧ (∃ t : completedAt x, Irreducible t) ∧
      (∀ t : completedAt x, Irreducible t → ForParameter π f ρ hf p i τ T a x t) ∧
      ∀ (y : Y) (hy : f y = x) (z : Y) (hz : f z = x),
        (∃ g, (ρ g).asIso.hom y = z) ∧
        ∀ (g : G) (hg : (ρ g).asIso.hom y = z),
          (∀ (j : Fin n) w, completedPull (ρ g).asIso.hom hg (pullAt ρ f hf z hz (g • j) w) =
            pullAt ρ f hf y hy j w) ∧
          (∀ m : Words (Fin n), divisor ρ f hf z hz (FreeAbelianGroup.map (g • ·) m) =
            divisor ρ f hf y hy m) ∧
          (x ∉ U → ∀ (t t' : completedAt x), Irreducible t → Irreducible t' →
            ∀ (u : completedAt y) (v : completedAt z), completedPull f hy t = u ^ 2 →
              completedPull f hz t' = v ^ 2 →
              ∃! b, ChangeUnit f hy (ρ g).asIso.hom hg u v b ∧ t' = t * b ^ 2)

include hi hc hτ hl ha branch in
/-- The source comparison for all points and all parameters. Use
`ForParameter.every_square` to specialize in either choice of sign. -/
theorem RegularPart.phase_one :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    SourceComparison π p i τ hf a T := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have H (x : X) (hx : IsClosed {x}) (t : completedAt x) (ht : Irreducible t) :=
    FixedBase.specialize π f ρ hf p i τ T a
      (fun y hy w hw => reg.source_at π p i τ hf hdim hdimY hi hc hτ hl a ha y hy w hw
        (branch y hy)) x hx t ht
  refine ⟨fun j => ⟨label_toBase ρ f hf j, label_finite ρ f hf j, label_surjective ρ f hf j⟩,
    label_deck ρ f hf, fun _ => existsUnique_desc ρ f hf, toBase_finite ρ f hf (Fin n),
    toBase_surjective ρ f hf (Fin n), quotient_curve ρ f hf (Fin n) π hdim,
    fun x hx => ⟨f.surjective x, exists_parameter π hdim x hx, H x hx, ?_⟩⟩
  intro y hy z hz
  refine ⟨same_fibre ρ f hf π hdim reg.affine_orbit z y (hy.trans hz.symm),
    fun g hg => ⟨pullAt_move ρ f hf y hy g z hg hz, ?_, ?_⟩⟩
  · subst z
    exact divisor_move ρ f hf y hy g hz
  · intro hU t t' ht ht' u v hu hv
    obtain ⟨d, ⟨_, _, charts⟩, _⟩ := H x hx t ht
    obtain ⟨_, ⟨_, _, _, _, _, _, dc, _, _, _, _, _, _, pull, _⟩, _⟩ :=
      (charts y hy).2 hU
    exact transport_square f hy hz _ hg (hf g) pull ht ht' hu hv

end Liu1912.CurveScheme

namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic FreeAbelianGroup

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {y : Y}
  {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {E : Type} [CommRing E] {s : G}
  [Finite (Points (toBase ρ f hf I) (f y))]
  (v : ∀ z : Points (toBase ρ f hf I) (f y), completedAt z.val ≃+* O)

/-- In the ordinary case L is the single Laurent field in the base
parameter. The labelled coordinate is onto and has index one. -/
theorem Presentation.ordinary_row [Algebra L E] (P : Presentation ρ f hf I y dc L E)
    (H : Ordinary ρ f hf I y π d dc) (j : I) :
    Function.Surjective (P.σ j) ∧
    ∀ a : Eˣ, (P.σ j a.val).order =
      toFinsupp (CurveFibre.valuation P.e v a) (atLabel ρ f hf y j) := by
  exact ⟨fun x => ⟨algebraMap L E x, (P.σ j).commutes x⟩, fun a => P.ordinary_order v H a j⟩

variable [Algebra K E] (P : Presentation ρ f hf I y dc K E)

/-- A fixed label has image precisely the embedded base field. -/
theorem Presentation.fixed_row [DecidableEq I] (H : Reflected ρ f hf I y π d dc s)
    (j : I) (hj : s • j = j) :
    Set.range (P.σ j) = Set.range (algebraMap K L) ∧
    ∀ a : Eˣ, (P.σ j a.val).order =
      2 * toFinsupp (CurveFibre.valuation P.e v a) (atLabel ρ f hf y j) := by
  refine ⟨Set.Subset.antisymm ?_ ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    have h := P.conjugate H j a
    rw [hj] at h
    exact ⟨⟨_, (fixed_iff _).mp h.symm⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K E x, (P.σ j).commutes x⟩
  · rw [P.reflected_order v H, ite_eq_left hj]

/-- On a two-element orbit a single factor maps onto L. The two
readings are conjugate and have the very same divisor coefficient. -/
theorem Presentation.exchanged_row [DecidableEq I] (H : Reflected ρ f hf I y π d dc s)
    (j : I) (hj : s • j ≠ j) :
    Function.Surjective (P.σ j) ∧
    atLabel ρ f hf y (s • j) = atLabel ρ f hf y j ∧
    (∀ a : E, P.σ (s • j) a = twist (P.σ j a)) ∧
    ∀ a : Eˣ,
      let m := toFinsupp (CurveFibre.valuation P.e v a) (atLabel ρ f hf y j)
      (P.σ j a.val).order = m ∧ (P.σ (s • j) a.val).order = m := by
  refine ⟨?_, (H.same _ _).mpr (.inr rfl), P.conjugate H j, fun a => ?_⟩
  · classical
    obtain ⟨w, _, _, hw⟩ := P.local_map j (H.moved j hj) (RingHom.id _) (fun _ => rfl)
    intro x
    let z := atLabel ρ f hf y j
    let e := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (completedAt z.val))
      (L := L) w
    let b : Meromorphic (toBase ρ f hf I) (f y) := Function.update 0 z (e.symm x)
    refine ⟨P.e.symm b, ?_⟩
    rw [← P.localRead_apply, RingEquiv.apply_symm_apply, hw]
    change e (b z) = x
    rw [show b z = e.symm x from Function.update_self .., e.apply_symm_apply]
  · have ho := P.reflected_order v H a j
    rw [ite_eq_right hj, one_mul] at ho
    refine ⟨ho, ?_⟩
    rw [P.conjugate H, order_twist (a.isUnit.map (P.σ j)).ne_zero]
    exact ho

end Liu1912.CurveQuotient
