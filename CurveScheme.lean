module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! Affine opens of normal integral curves, as in Liu v3, Construction 19.3.
Normality is imposed on the local rings of the scheme. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X : Scheme.{0}} {U : X.Opens} [AlgebraicGeometry.IsIntegral X]

theorem normal_sections (hU : IsAffineOpen U) [Nonempty U]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(X, U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let x : PrimeSpectrum Γ(X, U) := ⟨p, hp.isPrime⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec x)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf
      ⟨hU.fromSpec x, (hU.isoSpec.inv x).2⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec x)) p :=
    hU.isLocalization_stalk' x (hU.isoSpec.inv x).2
  exact (hn _).of_equiv (IsLocalization.algEquiv p.primeCompl
    (X.presheaf.stalk (hU.fromSpec x)) (Localization.AtPrime p)).toRingEquiv

omit [AlgebraicGeometry.IsIntegral X] in
theorem dimension_sections (hU : IsAffineOpen U) (hdim : topologicalKrullDim X ≤ 1) :
    Ring.KrullDimLE 1 Γ(X, U) := by
  rw [Ring.KrullDimLE, Order.krullDimLE_iff, ← ringKrullDim,
    Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
  change topologicalKrullDim (Spec Γ(X, U)) ≤ 1
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
  exact (topologicalKrullDim_subspace_le X U).trans hdim

theorem dedekind_sections [IsLocallyNoetherian X] (hU : IsAffineOpen U) [Nonempty U]
    (hdim : topologicalKrullDim X ≤ 1)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsDedekindDomain Γ(X, U) := by
  have hnoe : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hnormal := normal_sections hU hn
  have := dimension_sections hU hdim
  have h1 : Ring.DimensionLEOne Γ(X, U) :=
    ⟨fun h hp => hp.isMaximal_of_ne_bot h⟩
  exact { hnoe, hnormal, h1, (inferInstance : IsDomain Γ(X, U)) with }

theorem prime_zero_iff (hU : IsAffineOpen U) (x : U) :
    (hU.primeIdealOf x).asIdeal = 0 ↔ (x : X) = genericPoint X := by
  have : Nonempty U := ⟨x⟩
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using this)
  have hg : hU.primeIdealOf ⟨genericPoint X, hη⟩ = ⊥ :=
    hU.primeIdealOf_genericPoint.trans (genericPoint_eq_bot_of_affine _)
  constructor
  · intro h
    have e : hU.primeIdealOf x = hU.primeIdealOf ⟨genericPoint X, hη⟩ := by
      rw [hg]
      exact PrimeSpectrum.ext h
    exact (hU.fromSpec_primeIdealOf x).symm.trans
      ((congrArg hU.fromSpec e).trans (hU.fromSpec_primeIdealOf _))
  · intro h
    have e : x = ⟨genericPoint X, hη⟩ := Subtype.ext h
    rw [e, hg]
    rfl

/-- The generic point of an integral curve of positive dimension is not closed. -/
theorem closed_ne_generic (hdim : 0 < topologicalKrullDim X)
    (x : X) (hx : IsClosed {x}) : x ≠ genericPoint X := by
  rintro rfl
  have hs (y : X) : y = genericPoint X :=
    hx.closure_subset (show y ∈ closure {genericPoint X} from
      by rw [genericPoint_spec X]; trivial)
  have : Subsingleton X := ⟨fun a b => (hs a).trans (hs b).symm⟩
  exact hdim.not_ge (topologicalKrullDim_zero_of_discreteTopology X)

/-- A closed point of a positive-dimensional integral scheme yields the
nonzero maximal ideal used to complete the base of the cover. -/
theorem closed_prime (hU : IsAffineOpen U) (x : U) (hx : IsClosed {(x : X)})
    (hdim : 0 < topologicalKrullDim X) :
    (hU.primeIdealOf x).asIdeal.IsMaximal ∧ (hU.primeIdealOf x).asIdeal ≠ 0 :=
  ⟨hU.primeIdealOf_isMaximal_of_isClosed x hx,
    (prime_zero_iff hU x).not.mpr (closed_ne_generic hdim _ hx)⟩

end Liu1912.CurveScheme
