module

public import CurveAtlasParameter
public import CurveAtPoint

/-! A single interface to both branches of the source comparison.
It records the projection of the given model, the deck action, the
germs of the original Cartan projection and the geometric comparison
for *every* uniformizer of the completed base stalk. -/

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
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hp : p ≫ U.ι ≫ π = i ≫ πY)
    (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)
    (L : Atlas (p ≫ U.ι) τ U d α) (hd : algebraMap D P d = ∏ b, α b)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] {σ : Δ →* Aut Z}
    (E : Auxiliary (p ≫ U.ι) τ δ d₀ σ)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    (hker : ∀ g, δ g = 1 → g ∈ Subgroup.closure (Set.range simple))
    (heq : ∀ (g : G) b, α (g • b) = g • α b) (hlin : equations S.relations α)
    {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m} [MulAction G (Fin n)]
    (hl : T.LocalData) (acts : ∀ j t, simple j • t = T.s j t)
    (outer : ∃ g : G, ∀ j, g • j = T.d j)

def Realized (hdim : topologicalKrullDim X = 1) (T : Table n r m)
    [MulAction.IsPretransitive G (Fin n)] : Prop :=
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
      (∀ x : X, IsClosed {x} → (∃ y, f y = x) ∧ ∃ t : completedAt x, Irreducible t) ∧
      ∀ y : Y, ∀ hx : IsClosed {f y},
        (f y ∉ U → AtBranch L i f sq S ρ y hx) ∧
        ∀ t : completedAt (f y), Irreducible t → SourceAt π p i τ hf y t T simple

variable [Algebra.IsIntegral D P]

include hdim hi hp hτ tor L hd E hker heq hlin hl acts outer in
set_option maxHeartbeats 1800000 in
theorem source_of_connected [ConnectedSpace V] :
    letI := T.transitive G (fun j => ⟨simple j, acts j⟩) outer
    Realized πY π p i τ L S hdim T := by
  have := T.transitive G (fun j => ⟨simple j, acts j⟩) outer
  obtain ⟨hdimY, f, ⟨hc, e, _, _, _, ρ, ⟨hf, hρ, reg⟩, _⟩, _⟩ :=
    model_of_open πY π hdim U p i hi hp τ hτ tor
  refine ⟨inferInstance, f, ρ, hf, e, hdimY, reg, hc, hρ, ?_⟩
  subst πY
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  refine ⟨fun x hx => ⟨f.surjective x, exists_parameter π hdim x hx⟩, fun y hx => ?_⟩
  have atB := L.at_branch π hdim i hi f hc hd E S hker heq hlin hdimY ρ hρ hf reg y hx
  exact ⟨atB, fun t ht => reg.source_at π p i τ hf hdim hdimY hi hc hρ hl simple acts y hx t ht
    fun hu => AtBranch.inertia L i f hc S ρ (atB hu)⟩

variable [ConnectedSpace Z] [Etale d₀]
    (opposite : ∀ b, S.s (S.s b • b) = S.s b)
    (basis : ∀ j, ∃ b, S.s b = simple j)

include hdim hi hp hτ tor L hd E hker heq hlin hl acts outer opposite basis in
theorem source_of_atlas (a : V) (x : X) (hx : IsClosed {x}) (hu : x ∉ U) :
    letI := T.transitive G (fun j => ⟨simple j, acts j⟩) outer
    Realized πY π p i τ L S hdim T := by
  have := connected_of_atlas πY π hdim p i hi hp τ hτ tor L hd E S hker heq hlin
    opposite basis a x hx hu
  exact source_of_connected πY π hdim p i hi hp τ hτ tor L hd E S hker heq hlin hl acts outer

end Liu1912.Cartan
