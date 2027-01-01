module

public import CurveEtaleUnique
public import CurveCover
public import CurveChange

/-! Liu v3 p. 383. The preliminary choice of a point on the
diagram cover gives a unique formal lift and compatible coordinate,
before making any choice on the cameral curve. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Quadratic CurveSpec
open IsLocalRing

variable {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {p : Z ⟶ X}
    {x : X} {z : Z} {hz : p z = x} {d : completedAt x ≃+* O} {dz : completedAt z ≃+* O}

structure EtaleChoice (π : X ⟶ Spec (.of ℂ)) (p : Z ⟶ X) (hz : p z = x)
    (d : completedAt x ≃+* O) (dz : completedAt z ≃+* O) : Prop where
  base : ComplexDisc π x d
  above : ComplexDisc (p ≫ π) z dz
  pull : ∀ a, dz (completedPull p hz a) = d a

theorem EtaleChoice.over (A : EtaleChoice π p hz d dz) :
    formalDisc dz ≫ p = formalDisc d := by
  have e := formalDisc_map p hz d dz (RingHom.id O) A.pull
  exact e.trans ((congrArg (· ≫ formalDisc d) (Spec.map_id (.of O))).trans (Category.id_comp _))

theorem EtaleChoice.bijective (A : EtaleChoice π p hz d dz) :
    Function.Bijective (completedPull p hz) := by
  have h : completedPull p hz = (d.trans dz.symm).toRingHom := by
    apply RingHom.ext
    intro a
    exact dz.injective ((A.pull a).trans (dz.apply_symm_apply _).symm)
  rw [h]
  exact (d.trans dz.symm).bijective

theorem EtaleChoice.unique (A : EtaleChoice π p hz d dz)
    {dz' : completedAt z ≃+* O} (B : EtaleChoice π p hz d dz') : dz = dz' := by
  apply RingEquiv.ext
  intro a
  obtain ⟨b, rfl⟩ := A.bijective.2 a
  rw [A.pull, B.pull]

theorem EtaleChoice.unique_lift [LocallyOfFiniteType π] [Etale p] (A : EtaleChoice π p hz d dz) :
    ∃! k : space O ⟶ Z, k ≫ p = formalDisc d ∧ k (closedPoint O) = z := by
  have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ π)
  refine ⟨formalDisc dz, ⟨A.over, formalDisc_closed dz⟩, ?_⟩
  rintro k ⟨hk, hz'⟩
  exact etale_unique p π (hk.trans A.over.symm)
    (by rw [← Category.assoc, hk, A.base.formal_over]) (hz'.trans (formalDisc_closed dz).symm)

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth π]
    [AlgebraicGeometry.IsFinite p] [AlgebraicGeometry.Surjective p] [Etale p]
    {Δ : Type} [Group Δ] [Finite Δ] (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ p = p)
    (tor : ∀ z : Z, IsClosed {p z} → ∀ w : Z, p w = p z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

include deck tor in
theorem etale_choice (hdim : topologicalKrullDim X = 1) (hx : IsClosed {x})
    (hz : p z = x) (hd : ComplexDisc π x d) :
    ∃! dz, EtaleChoice π p hz d dz := by
  subst x
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset
    (x := p z) (U := ⊤) (by simp)
  have he : EtaleOrbit p σ :=
    ⟨U, hU, ⟨⟨_, hu⟩⟩, inferInstance, fun w _ => tor w⟩
  have stab (g : Δ) (e : (σ g).asIso.hom z = z) : g = 1 :=
    (tor z hx z rfl).unique e (by rw [map_one]; rfl)
  let t := d.symm PowerSeries.X
  have ht : Irreducible t := PowerSeries.irreducible_X.map d.symm
  obtain ⟨d', hd', eq, un, _⟩ := geometric_parameters π p hdim σ deck he z hx t ht
  have ed := hd'.unique hd eq (d.apply_symm_apply _)
  subst d'
  obtain ⟨dz, c, _⟩ := un stab
  have A : EtaleChoice π p rfl d dz := ⟨hd, c.above, by rw [completedPull_rfl]; exact c.pull⟩
  exact ⟨dz, A, fun _ B => B.unique A⟩

end Liu1912.CurveScheme

