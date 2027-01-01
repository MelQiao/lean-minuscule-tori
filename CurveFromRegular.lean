module

public import CurveAtPoint

/-! Source geometry of Proposition 19.13, Step 2, starting with the
regular covering in Construction 19.3(1). There are two alternative
inputs at a branch point. The second one only uses cocharacter data at
the geometric generic fibre and recovers every reflection in the fibre. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic

variable {X Y V : Scheme.{0}} {G : Type} [Group G]
  (σ : Y ⟶ Spec (.of ℂ)) [Smooth σ] [IsProper σ]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  (hdim : topologicalKrullDim X = 1) (U : X.Opens)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p] [ConnectedSpace V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
  (hp : p ≫ U.ι ≫ π = i ≫ σ)
  (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
  (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  (B : Marking T G) (hl : T.LocalData)

include hdim hi hp hτ tor hl in
set_option maxHeartbeats 1800000 in
theorem source_from_open :
    letI := finite_of_regular_orbit π U p τ hτ tor
    letI := B.transitive
    ∃ (f : Y ⟶ X) (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
      (e : f ≫ π = σ) (hdimY : topologicalKrullDim Y ≤ 1) (reg : RegularPart f ρ U),
      i ≫ f = p ≫ U.ι ∧ (∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) ∧
      letI : Smooth (f ≫ π) := e.symm ▸ (inferInstanceAs (Smooth σ))
      letI : IsProper (f ≫ π) := e.symm ▸ (inferInstanceAs (IsProper σ))
      letI := (reg.curves π hdim hdimY).1
      letI := (reg.curves π hdim hdimY).2.1
      letI := (reg.curves π hdim hdimY).2.2.1
      letI := (reg.curves π hdim hdimY).2.2.2
      (∀ x : X, IsClosed {x} → (∃ y, f y = x) ∧ ∃ t : completedAt x, Irreducible t) ∧
      (∀ (y : Y), IsClosed {f y} → ∀ (t : completedAt (f y)), Irreducible t →
        (f y ∉ U → ∃ s, Table.IsReflection B.simple s ∧ ExactInertia ρ y s) →
        SourceAt π p i τ hf y t T B.simple) ∧
      (FaithfulSMul G (Fin n) → ∀ {c : Fin r} {height : Fin r → ℕ}, T.Paths c height →
        ∀ (x : X), IsClosed {x} → reg.reflectionInput T B π hdim hdimY hf x →
          x ∉ U ∧ AllReflections ρ f x B.simple ∧
          ∀ (y : Y), f y = x → ∀ (t : completedAt (f y)), Irreducible t →
            SourceAt π p i τ hf y t T B.simple) := by
  have := finite_of_regular_orbit π U p τ hτ tor
  have := B.transitive
  obtain ⟨hdimY, f, ⟨hc, e, _, _, _, ρ, ⟨hf, hρ, reg⟩, _⟩, _⟩ :=
    model_of_open σ π hdim U p i hi hp τ hτ tor
  refine ⟨f, ρ, hf, e, hdimY, reg, hc, hρ, ?_⟩
  subst σ
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have atPoint := fun (y : Y) (hx : IsClosed {f y}) (t : completedAt (f y)) (ht : Irreducible t) =>
    reg.source_at π p i τ hf hdim hdimY hi hc hρ hl B.simple B.acts y hx t ht
  refine ⟨fun x hx => ⟨f.surjective x, exists_parameter π hdim x hx⟩, atPoint, ?_⟩
  intro hfaith c height path x hx input
  have hall := reg.branches_of_labels B π hdim hdimY hf hl path x hx input
  refine ⟨?_, hall, fun y hy t ht => atPoint y (hy.symm ▸ hx) t ht (fun _ => hall.1 y hy)⟩
  intro hu
  obtain ⟨z, rfl⟩ := f.surjective x
  obtain ⟨s, hs, he⟩ := hall.1 z rfl
  apply (Table.branch_of_reflection hl B.simple B.acts hs).1
  apply (reg.orbit z hu hx z rfl).unique ((he s).mpr (.inr rfl))
  rw [map_one]
  rfl

end Liu1912.CurveScheme
