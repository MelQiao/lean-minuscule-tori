module

public import CurvePairProducts
public import CurvePairForms

/-! From affine pair algebras and a twisted characteristic to the
actual regular scheme, auxiliary projection, and canonical family. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {D : Data O d} (A : Deck D (σ.comp (diagram η)) (fun g => deck (diagram η g)))
    [IsAffineHom d] (cov : ∀ x : X, ∃ i, x ∈ O i) (U : X.Opens)
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

def Deck.auxiliary (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
    ∃! g : Δ, (σ g).asIso.hom z = w) :
    Auxiliary (D.q cov U) (A.τ cov U) (diagram η) d σ where
  map := D.toZ cov U
  base := D.toZ_base cov U
  move := A.τ_aux cov U
  deck := deck
  free z hz g hg := by
    obtain ⟨k, _, hk⟩ := tor z hz z rfl
    exact (hk g hg).trans (hk 1 (by change (σ 1).asIso.hom z = z; rw [map_one]; rfl)).symm

variable {A} (C : Coordinates η π deck A) [Module.Finite ℂ M]

theorem Coordinates.over (i : Chart O) (b : weylRing P) :
    sectionMap P π (D.q cov U) i.S (C.tensor cov U i) b.val =
      (A.auxiliary cov U tor).pull i.S (C.h i b) := by
  rw [C.section_eq]
  change D.coeff cov U i (C.t i b.val) = _
  rw [C.onWeyl]
  exact congr($(D.coeff_aux cov U i).hom (C.h i b))

theorem Coordinates.product_open (i : Chart O) (le : i.S ≤ U) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
    PairAlgebra (C.h i).toRingHom ((A.auxiliary cov U tor).pull i.S)
      (sectionMap P π (D.q cov U) i.S (C.tensor cov U i)) (C.over cov U tor i) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
  have := D.coeff_iso cov U i le
  apply (pairAlgebra_iff _ _ _ _).mpr
  refine (C.product i).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (D.coeff cov U i))
    (by simp) (by simp) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, asIso_hom]
    exact D.coeff_aux cov U i
  · rw [Iso.refl_hom, Category.id_comp, asIso_hom, C.section_eq]
    rfl

variable [Fintype R] {C U} (K : Centers C U)

def Centers.pair (x : X) (hx : IsClosed {x}) :
    Pair η π (A.τ_base cov U) (A.auxiliary cov U tor) x where
  U := (K.idx x hx).S
  mem := K.mem x hx
  affine := (K.idx x hx).aff
  h := C.h (K.idx x hx)
  t := C.tensor cov U (K.idx x hx)
  over := C.over cov U tor (K.idx x hx)
  linear := C.tensor_move cov U (K.idx x hx)
  discriminant := K.disc x hx
  disc_eq := K.disc_eq x hx

variable [X.IsSeparated]

def Centers.family : CanonicalFamily η π (deck_over (D.p cov U) (A.τ cov U)
    (A.τ_over cov U)) (A.auxiliary cov U tor) U where
  pair := K.pair cov tor
  frame x hx := C.frame (K.idx x hx)
  form x hx y hy := C.overlap cov U (K.idx x hx) (K.idx y hy)
  regular := K.regular
  simple := K.simple

theorem Centers.fibreProducts : (K.family cov tor).fibreProducts := by
  intro x hx hU
  obtain ⟨le, unit⟩ := K.shrunk x hx hU
  exact ⟨le, D.aff_open cov U (K.idx x hx) le, unit, C.product_open cov U tor (K.idx x hx) le⟩

end Liu1912.Cartan.Based.PairGlue
