module

public import TargetJoint

/-! Liu v3, pp. 371–372 and 383–384. Apply the original geometric
source theorem, then identify the target using the very same local
charts. The centralizer and its normalized generic splitting are
specified before the closed point or its parameter is chosen. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient Target Coalgebra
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

omit [Finite (GroupOf η)] in
/-- New character x at g c reads the old character g⁻¹x at c.
This also fixes the direction for elements of order three. -/
theorem change_on_roots (g : GroupOf η) (x : P.rootSpan ℤ) (i : Fin n) :
    letI := labelAction η c h
    Liu1912.evaluate i (rootCharacters c h spanP (rootAction (symmetries η g)⁻¹ x)) =
      Liu1912.evaluate (g • i) (rootCharacters c h spanP x) := by
  let _ := labelAction η c h
  rw [character_pairing, character_pairing, integral_label_equivariant]
  rfl

omit [Finite (GroupOf η)] in
theorem reflection_on_roots (s : GroupOf η) (b : Branch T)
    (hb : letI := labelAction η c h; ∀ j, s • j = b.s j) (x : P.rootSpan ℤ) :
    b.act (rootCharacters c h spanP x) =
      rootCharacters c h spanP (rootAction (symmetries η s)⁻¹ x) := by
  let _ := labelAction η c h
  apply char_ext
  intro i
  rw [act_eval, ← hb, change_on_roots]

include hl hi hc hτ branch in
theorem phase_two :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := labelAction η c h
    letI := transitive η c h he
    letI := quotient_integral ρ f hf (Fin n)
    letI := (genericPull f).toAlgebra
    ∀ {G A D : Type} [CommRing G] [HopfAlgebra X.functionField G]
      [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
      [AddCommGroup D] [Module X.functionField D]
      (C : Centralizer X.functionField G A D)
      (J : C.Normalization Y.functionField (P.rootSpan ℤ)),
      ByLabel ρ f hf J.split (labelled c h) →
      ∀ x : X, IsClosed {x} → ∀ t : completedAt x, Irreducible t →
        Joint c h spanP ρ f hf C J π U (walls (embed η) B ι) x t := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  let _ := (genericPull f).toAlgebra
  intro G A D _ _ _ _ _ _ _ C J law x hx t ht
  have src := (phase_one η c h hl he reg π hdim hdimY p i hi hc τ hτ hf branch).2
  have atT := (src.2.2.2.2.2.2 x hx).2.2.1 t ht
  exact joint_of_source c h spanP ρ f hf rfl C J π U _ law p i τ x t atT

end Liu1912.Cartan.Based.Xmin
