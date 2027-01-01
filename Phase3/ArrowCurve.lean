module

public import ArrowUnique
public import TargetAnchor
public import PhaseTwo

/-! Specialize the generic construction to the two curves used
in Phase 1. The auxiliary ordinary place proves a rank equality and
separation. It does not occur in the resulting morphism. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Cartan.Based.Xmin Coalgebra Quadratic
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {n : ℕ} [NeZero n] [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)
local notation "Z₀" => (quotient ρ f hf (Fin n))
local notation "l₀" => (toBase ρ f hf (Fin n))
local notation "E₀" => (Scheme.functionField Z₀)

variable (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π]
  {V : Scheme.{0}} {U : X.Opens} (p : V ⟶ U.toScheme) (i : V ⟶ Y) (τ : G →* Aut V)
  {r : ℕ} {k : ℤ} (T : Table n r k) (simple : Fin r → G)
  (reg : RegularPart f ρ U) (src : SourceComparison π p i τ hf simple T)

include reg src in
omit [Smooth π] in
theorem curve_sheets :
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := (genericPull f).toAlgebra
    letI := (genericPull l₀).toAlgebra
    Function.Bijective (sheets (genericSheet (n := n) ρ f hf rfl)) := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨a, ha⟩ := reg.connected.nonempty
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := (U : Set X))
    ⟨f a, ha⟩ U.isOpen.isLocallyClosed
  obtain ⟨y, rfl⟩ := f.surjective x
  obtain ⟨_, ⟨t, ht⟩, points, _⟩ := src.2.2.2.2.2.2 _ hxc
  obtain ⟨d, ⟨_, _, atY⟩, _⟩ := points t ht
  obtain ⟨_, _, dc, ⟨_, _, _, _, _, H, J, _⟩, _⟩ := (atY y rfl).1 hx
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  let _ := (genericPull f).toAlgebra
  let _ := (genericPull l₀).toAlgebra
  let _ := (expansion d).toAlgebra
  obtain ⟨hv, P, hP, _, bij, _⟩ := identify_ordinary π f ρ hf y hxc H J
  have := finite_generic l₀
  let v : H₀ →ₐ[F₀] L := ⟨expansion dc, DFunLike.congr_fun hv⟩
  apply sheets_bijective _ v P.σ _ bij
  exact hP

variable (hdim : topologicalKrullDim X = 1) (he : EtaleOrbit f ρ)

include π hdim hf he in
omit [IsProper π] in
theorem curve_fixed :
    letI := (genericPull f).toAlgebra
    ∀ z : H₀, (∀ v : H₀ →ₐ[F₀] H₀, v z = z) → ∃ y : F₀, algebraMap F₀ H₀ y = z := by
  let _ := (genericPull f).toAlgebra
  let _ := fieldAction ρ
  have := galois_of_open π f hdim ρ hf he
  intro z hz
  exact Algebra.IsInvariant.isInvariant (G := G) z fun g =>
    hz (MulSemiringAction.toAlgHom F₀ H₀ g)

variable {A M : Type} [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup M] (w : Fin n → M →+ ℤ)
  {S : Type} [CommRing S] [Algebra X.functionField S]

include reg src hdim in
theorem from_curve :
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := (genericPull f).toAlgebra
    letI := (genericPull l₀).toAlgebra
    ∀ (W : Model F₀ S E₀) (e : AddMonoidAlgebra H₀ M ≃ₐc[H₀] H₀ ⊗[F₀] A),
      ByLabel ρ f hf e w →
      ∃! μ, Defines W e (genericSheet ρ f hf rfl) w μ := by
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull f).toAlgebra
  let _ := (genericPull l₀).toAlgebra
  intro W e law
  apply unique_from_lattice W e _ w (curve_sheets ρ f hf π p i τ T simple reg src)
  apply generic_arrow _ _ _ _ (curve_fixed ρ f hf π hdim reg.affine_orbit)
  intro v
  obtain ⟨g, hg, _⟩ := geometric_orbit π f hdim ρ hf reg.affine_orbit (RingHom.id H₀)
    v.toRingHom v.commutes
  have eq : v.toRingHom = genericPull (ρ g).asIso.hom := RingHom.ext hg
  refine ⟨MulAction.toPerm g, fun j => ⟨?_, ?_⟩⟩
  · apply AlgHom.ext
    intro b
    change v.toRingHom (generic_label ρ f hf (RingHom.id H₀) (g • j) b) =
      generic_label ρ f hf (RingHom.id H₀) j b
    rw [eq]
    exact DFunLike.congr_fun (generic_label_move ρ f hf (RingHom.id H₀) g j) b
  · intro a
    rw [eq]
    exact atLabel_move ρ f hf e w law g j a

end Liu1912.Arrow
