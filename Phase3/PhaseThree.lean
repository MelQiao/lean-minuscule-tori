module

public import ArrowChoices

/-! Liu v3, Proposition 19.13, Step 2, pp. 383–385, local part.
Use the frozen Phase 1 hypotheses together with the generic
centralizer, its normalized splitting and their descent law. The
morphism is uniquely specified before any place or coordinate. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {m : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r m}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (hl : T.LocalData)
  (he : ∃ δ : Δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
  [Finite (GroupOf η)] {X Y V : Scheme.{0}}
  {f : Y ⟶ X} {ρ : GroupOf η →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U) (π : X ⟶ Spec (.of ℂ))
  [Smooth π] [IsProper π] [ConnectedSpace X] [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Nonempty V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) (hc : i ≫ f = p ≫ U.ι)
  (τ : GroupOf η →* Aut V) (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (branch : ∀ y : Y, IsClosed {f y} → f y ∉ U → ∃ α : R, ExactInertia ρ y (mirror (embed η) α))
  (spanP : Function.Surjective (value P))

def LocalStep : Prop :=
  letI := (reg.curves π hdim hdimY).1
  letI := (reg.curves π hdim hdimY).2.1
  letI := (reg.curves π hdim hdimY).2.2.1
  letI := (reg.curves π hdim hdimY).2.2.2
  letI := labelAction η c h
  letI := transitive η c h he
  letI := quotient_integral ρ f hf (Fin n)
  letI := (genericPull f).toAlgebra
  (∃ (S : Type) (_ : CommRing S) (_ : Algebra X.functionField S),
    Nonempty (WeilModel η c h he ρ f hf S)) ∧
  ∀ {G A D : Type} [CommRing G] [HopfAlgebra X.functionField G]
      [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
      [AddCommGroup D] [Module X.functionField D]
      (C : Centralizer X.functionField G A D)
      (J : C.Normalization Y.functionField (P.rootSpan ℤ)),
    ByLabel ρ f hf J.split (labelled c h) →
    ∀ {S : Type} [CommRing S] [Algebra X.functionField S] (W : WeilModel η c h he ρ f hf S),
      (∃! μ, Specifies η c h he ρ f hf rfl C J W μ) ∧
      ∀ μ, Specifies η c h he ρ f hf rfl C J W μ →
        ∀ x : X, IsClosed {x} →
          (∃ y, f y = x) ∧ (∃ t : completedAt x, Irreducible t) ∧
          (∀ t : completedAt x, Irreducible t →
            AtParameter η c h he ρ f hf C J W μ spanP π U x t) ∧
          ChoiceLaw η c h he ρ f hf C W μ π U x

include hl hi hc hτ branch in
theorem phase_three [NeZero r] (simple : ∀ i, Frame T (T.s i)) :
    LocalStep η c h he reg π hdim hdimY hf spanP := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := toBase_finite ρ f hf (Fin n)
  let _ := (genericPull f).toAlgebra
  let _ := (genericPull (toBase ρ f hf (Fin n))).toAlgebra
  have src := (phase_one η c h hl he reg π hdim hdimY p i hi hc τ hτ hf branch).2
  refine ⟨exists_global (toBase ρ f hf (Fin n)), ?_⟩
  intro G A D _ _ _ _ _ _ _ C J law S _ _ W
  have unique := from_curve ρ f hf π p i τ T (walls (embed η) B ι) reg src hdim
    (labelled c h) W J.split law
  refine ⟨unique, ?_⟩
  intro μ given x hx
  have ready := prepare η c h he ρ f hf rfl C J W μ
    (curve_sheets ρ f hf π p i τ T _ reg src) given
  obtain ⟨above, params, all, move⟩ := src.2.2.2.2.2.2 x hx
  have atT (t) (ht : Irreducible t) := at_parameter η c h he ρ f hf rfl C J W μ spanP
    π U x t hdim reg p i hc τ hτ simple ready law hx (all t ht)
  exact ⟨above, params, atT, choice_law η c h he ρ f hf C W μ π U x J spanP
    (fun y hy z hz => (move y hy z hz).1) atT⟩

end Liu1912.Cartan.Based.Xmin
