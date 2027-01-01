module

public import CurveLocalReflection
public import CurveGenerators
public import CurveGeometric
public import CurveChange

/-! Two entry points for the simple branch in Liu v3. A single
base disc with the local cocharacter information suffices. The parameter
in the conclusion can subsequently be chosen independently of this disc. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient CurveGlobal Curve Quadratic

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}
  {G : Type} [Group G] [MulAction G (Fin n)]

/-- A marking of the simple and outer generators of the deck group.
The two outer elements may be the diagram generator and the identity. -/
structure Marking (T : Table n r k) (G : Type) [Group G] [MulAction G (Fin n)] where
  simple : Fin r → G
  outer : G
  second : G
  extra : Fin n → Fin n
  generates : Subgroup.closure (Set.range simple ∪ {outer, second}) = ⊤
  acts : ∀ i j, simple i • j = T.s i j
  diagram : ∀ j, outer • j = T.d j
  other : ∀ j, second • j = extra j
  permutes : T.Diagram extra

variable (B : Marking T G)

include B in
theorem Marking.transitive : MulAction.IsPretransitive G (Fin n) :=
  T.transitive G (fun i => ⟨B.simple i, B.acts i⟩) ⟨B.outer, B.diagram⟩

variable [Finite G]

include B in
theorem Marking.moves (g : G) : T.Move B.extra (fun j => g • j) :=
  T.move_of_generators B.simple B.outer B.second B.extra B.generates B.acts B.diagram B.other g

variable {X Y : Scheme.{0}} {f : Y ⟶ X} {ρ : G →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U)
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

local notation "Ω" => AlgebraicClosure L

/-- The geometric generic-fibre input is needed for just one choice of
parameter. It makes no reference to a point of the special fibre. -/
def RegularPart.reflectionInput (T : Table n r k) (B : Marking T G)
    (reg : RegularPart f ρ U) (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π]
    [Smooth (f ≫ π)] [IsProper (f ≫ π)]
    (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (x : X) : Prop :=
  letI := B.transitive
  letI := (reg.curves π hdim hdimY).1
  letI := (reg.curves π hdim hdimY).2.1
  letI := (reg.curves π hdim hdimY).2.2.1
  letI := (reg.curves π hdim hdimY).2.2.2
  letI := LocallyOfFiniteType.isLocallyNoetherian π
  letI := quotient_integral ρ f hf (Fin n)
  ∃ (d : completedAt x ≃+* O) (M : Type) (_ : MulAction (Ω ≃ₐ[K] Ω) M),
    ComplexDisc π x d ∧ ReflectedLabels T ρ f hf x d M

variable [FaithfulSMul G (Fin n)] (hl : T.LocalData)
    {c : Fin r} {height : Fin r → ℕ} (path : T.Paths c height)
    (x : X) (hx : IsClosed {x})
    (labels : reg.reflectionInput T B π hdim hdimY hf x)

include hl path labels hx in
theorem RegularPart.branches_of_labels : AllReflections ρ f x B.simple := by
  have := B.transitive
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := quotient_integral ρ f hf (Fin n)
  obtain ⟨d, M, _, hd, h⟩ := labels
  have one := one_of_reflected_labels T ρ f hf x d M π hdim reg.affine_orbit hl h hx hd
  exact all_of_one ρ f hf x hl B.simple B.acts path one π hdim reg.affine_orbit
    B.permutes B.moves

end Liu1912.CurveScheme
