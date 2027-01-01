module

public import CurveSquareOver

/-! Lemma 19.4(2) with a prescribed point of the diagram cover.
The lift is independent of the choice of parameter. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme


variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {R : Type} [Fintype R] [MulAction G R] {α : R → P} {d : D}
    (πY : Y ⟶ Spec (.of ℂ)) [Smooth πY] [IsProper πY]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme)
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (τ : G →* Aut V)
    (L : Atlas (p ≫ U.ι) τ U d α)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] {σ : Δ →* Aut Z}
    (E : Auxiliary (p ≫ U.ι) τ δ d₀ σ)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m} [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)]

def Chosen (hdim : topologicalKrullDim X = 1) (T : Table n r m) : Prop :=
  ConnectedSpace V ∧
  ∃ (f : Y ⟶ X) (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
      (e : f ≫ π = πY) (hdimY : topologicalKrullDim Y ≤ 1) (reg : RegularPart f ρ U)
      (sq : i ≫ f = p ≫ U.ι),
      (∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) ∧
      letI : Smooth (f ≫ π) := e.symm ▸ (inferInstanceAs (Smooth πY))
      letI : IsProper (f ≫ π) := e.symm ▸ (inferInstanceAs (IsProper πY))
      letI := (reg.curves π hdim hdimY).1
      letI := (reg.curves π hdim hdimY).2.1
      letI := (reg.curves π hdim hdimY).2.2.1
      letI := (reg.curves π hdim hdimY).2.2.2
      ((∀ x : X, IsClosed {x} → (∃ y, f y = x) ∧ ∃ t : completedAt x, Irreducible t) ∧
      ∀ y : Y, ∀ hx : IsClosed {f y},
        (f y ∉ U → AtBranch L i f sq S ρ y hx) ∧
        ∀ t : completedAt (f y), Irreducible t → SourceAt π p i τ hf y t T simple) ∧
      ∃ aux : Y ⟶ Z, i ≫ aux = E.map ∧ aux ≫ d₀ = f ∧
        (∀ g, (ρ g).asIso.hom ≫ aux = aux ≫ (σ (δ g)).asIso.hom) ∧
        ∀ x : X, ∀ hx : IsClosed {x}, x ∉ U → ∀ z : Z, d₀ z = x →
          ∀ s : G, Table.IsReflection simple s →
          ∃ (y : Y) (hy : f y = x), aux y = z ∧ ExactInertia ρ y s ∧
            AtBranch L i f sq S ρ y (hy.symm ▸ hx) ∧
            SquareOver π p i f sq τ ρ hf L S T aux E.map x y hy hx s

variable (onto : Function.Surjective δ)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (ker : δ.ker = Subgroup.closure (Set.range simple))
    (conj : ∀ {s t}, Table.IsReflection simple s → Table.IsReflection simple t →
      ∃ g ∈ Subgroup.closure (Set.range simple), g * s * g⁻¹ = t)

include hi onto tor ker conj in
set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
theorem Realized.choose (h : Realized πY π p i τ L S hdim T) :
    Chosen πY π p i τ L E S hdim T := by
  obtain ⟨hv, f, ρ, hf, e, hdimY, reg, sq, ei, H⟩ := h
  refine ⟨hv, f, ρ, hf, e, hdimY, reg, sq, ei, ?_⟩
  subst πY
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  obtain ⟨j, ⟨hj, hjf, move⟩, _⟩ :=
    auxiliary_extension f ρ π hdim hf δ d₀ σ E.deck i hi τ ei E.map
      (E.base.trans sq.symm) E.move hdimY
  refine ⟨H, j, hj, hjf, move, fun x hx hu z hz s hs => ?_⟩
  have atB (y : Y) (hy : f y = x) : AtBranch L i f sq S ρ y (hy.symm ▸ hx) :=
    (H.2 y (hy.symm ▸ hx)).1 (by rw [hy]; exact hu)
  obtain ⟨y, hy, hz', he⟩ := choose_inertia f ρ hf j d₀ δ onto σ hjf move tor simple ker
    conj x hx z hz (fun y hy => AtBranch.inertia L i f sq S ρ (atB y hy)) s hs
  exact ⟨y, hy, hz', he, atB y hy, square_over π p i f sq τ ρ hf L S T j E.map hj
    x y hy hx hu (H.1 x hx).2 s he (atB y hy) (H.2 y (hy.symm ▸ hx)).2⟩

end Liu1912.Cartan
