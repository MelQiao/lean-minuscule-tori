module

public import CurveSchemeCover
public import CurveSchemeStalk

/-! The support of a geometric fibre as the actual primes of the
section ring over the ideal of the base point. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsAffineHom f] {U : X.Opens}
  (hU : IsAffineOpen U) (x : U)

def primeAbove (y : {y : Y // f y = (x : X)}) :
    letI := (f.app U).hom.toAlgebra
    (hU.primeIdealOf x).asIdeal.primesOver Γ(Y, f ⁻¹ᵁ U) := by
  let _ := (f.app U).hom.toAlgebra
  have hy : f y.val ∈ U := y.property.symm ▸ x.property
  refine ⟨((hU.preimage f).primeIdealOf ⟨y.val, hy⟩).asIdeal, inferInstance, ⟨?_⟩⟩
  exact (congrArg (fun z => (hU.primeIdealOf z).asIdeal) (Subtype.ext y.property.symm)).trans
    (comap_point f hU (hU.preimage f) y.val hy)

theorem primeAbove_bijective : Function.Bijective (primeAbove f hU x) := by
  let _ := (f.app U).hom.toAlgebra
  let hV := hU.preimage f
  constructor
  · intro y z he
    have hy : f y.val ∈ U := y.property.symm ▸ x.property
    have hz : f z.val ∈ U := z.property.symm ▸ x.property
    have e : hV.primeIdealOf ⟨y.val, hy⟩ = hV.primeIdealOf ⟨z.val, hz⟩ :=
      PrimeSpectrum.ext (congrArg Subtype.val he)
    exact Subtype.ext ((hV.fromSpec_primeIdealOf _).symm.trans
      ((congrArg hV.fromSpec e).trans (hV.fromSpec_primeIdealOf _)))
  · intro q
    let Q : PrimeSpectrum Γ(Y, f ⁻¹ᵁ U) := ⟨q.val, q.property.1⟩
    let z : f ⁻¹ᵁ U := hV.isoSpec.inv Q
    have hz : hV.primeIdealOf z = Q :=
      congrArg (fun g : Spec Γ(Y, f ⁻¹ᵁ U) ⟶ Spec Γ(Y, f ⁻¹ᵁ U) => g Q) hV.isoSpec.inv_hom_id
    have hc : hU.primeIdealOf ⟨f z.val, z.property⟩ = hU.primeIdealOf x := by
      apply PrimeSpectrum.ext
      rw [comap_point f hU hV z.val z.property]
      change (hV.primeIdealOf z).asIdeal.comap (f.app U).hom = _
      rw [hz]
      exact (Ideal.over_def q.val (hU.primeIdealOf x).asIdeal).symm
    have he : f z.val = x.val := (hU.fromSpec_primeIdealOf _).symm.trans
      ((congrArg hU.fromSpec hc).trans (hU.fromSpec_primeIdealOf _))
    exact ⟨⟨z.val, he⟩, Subtype.ext (congrArg PrimeSpectrum.asIdeal hz)⟩

def fibreEquiv :
    letI := (f.app U).hom.toAlgebra
    {y : Y // f y = (x : X)} ≃ (hU.primeIdealOf x).asIdeal.primesOver Γ(Y, f ⁻¹ᵁ U) :=
  Equiv.ofBijective _ (primeAbove_bijective f hU x)

theorem fibreEquiv_apply (y : {y : Y // f y = (x : X)}) (hy : f y.val ∈ U) :
    (fibreEquiv f hU x y).val = ((hU.preimage f).primeIdealOf ⟨y.val, hy⟩).asIdeal := rfl

end Liu1912.CurveScheme
