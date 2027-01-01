module

public import CurveWeilBase
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Representability of the units of a finite algebra after extension of scalars.
The two lists of variables describe an element and its inverse in an arbitrary
vector space basis. No splitting field coordinates are used. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeilBase
open TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {K : Type} [Field K] {E D R S : Type} [CommRing E] [Algebra K E]
  [CommRing D] [Algebra K D] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

theorem change_comp (f : R →ₐ[K] S) (g : S →ₐ[K] D) (z : E ⊗[K] R) :
    change K E (g.comp f) z = change K E g (change K E f z) := by
  rw [change, Algebra.TensorProduct.map_id_comp]
  rfl

section
variable {ι : Type} [Finite ι] (b : Module.Basis ι K E)

def entries (D : Type) [CommRing D] [Algebra K D] :
    E ⊗[K] D ≃ₗ[K] (ι → D) :=
  (TensorProduct.comm K E D).trans ((b.baseChange D).equivFun.restrictScalars K)

theorem entries_tmul (a : E) (d : D) (i : ι) :
    entries b D (a ⊗ₜ[K] d) i = b.repr a i • d := by
  change (b.baseChange D).equivFun (TensorProduct.comm K E D (a ⊗ₜ[K] d)) i = _
  rw [TensorProduct.comm_tmul, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]

theorem entries_change (f : R →ₐ[K] D) (z : E ⊗[K] R) (i : ι) :
    entries b D (change K E f z) i = f (entries b R z i) := by
  induction z using TensorProduct.inductionOn with
  | add x y ih jh =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ih, jh, map_add]
  | tmul a x =>
    rw [change, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      entries_tmul, entries_tmul, map_smul]

local notation "P" => MvPolynomial (Bool × ι) K

def generic (t : Bool) : E ⊗[K] P :=
  (entries b P).symm (fun i => MvPolynomial.X (t, i))

theorem entries_generic (f : P →ₐ[K] D) (t : Bool) (i : ι) :
    entries b D (change K E f (generic b t)) i = f (MvPolynomial.X (t, i)) := by
  rw [entries_change, generic, LinearEquiv.apply_symm_apply]

/-- The only equations say that the two elements multiply to one. -/
def relations : Ideal P :=
  Ideal.span (Set.range (entries b P (generic b true * generic b false - 1)))

theorem relations_le (f : P →ₐ[K] D) :
    relations b ≤ RingHom.ker f ↔
      change K E f (generic b true) * change K E f (generic b false) = 1 := by
  rw [relations, Ideal.span_le, ← sub_eq_zero, ← map_mul, ← map_one (change K E f),
    ← map_sub, ← (entries b D).injective.eq_iff, map_zero, funext_iff]
  constructor
  · intro h i
    rw [entries_change]
    exact RingHom.mem_ker.mp (h (Set.mem_range_self i))
  · rintro h _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [← entries_change]
    exact h i

abbrev coordinateRing := P ⧸ relations b

local notation "π" => Ideal.Quotient.mkₐ K (relations b)

def universal : (E ⊗[K] coordinateRing b)ˣ :=
  Units.mkOfMulEqOne (change K E π (generic b true)) (change K E π (generic b false))
    (by
      apply (relations_le b π).mp
      intro z hz
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hz)

theorem universal_injective :
    Function.Injective (fun f : coordinateRing b →ₐ[K] D => push K f (universal b)) := by
  intro f g h
  have he (t : Bool) :
      change K E (f.comp π) (generic b t) = change K E (g.comp π) (generic b t) := by
    rw [change_comp, change_comp]
    cases t
    · exact congrArg Units.inv h
    · exact congrArg Units.val h
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  rintro ⟨t, i⟩
  rw [← entries_generic b, ← entries_generic b, he]

def substitute (u : (E ⊗[K] D)ˣ) : P →ₐ[K] D :=
  MvPolynomial.aeval (fun ti => entries b D (if ti.1 then u.val else u.inv) ti.2)

theorem substitute_generic (u : (E ⊗[K] D)ˣ) (t : Bool) :
    change K E (substitute b u) (generic b t) = if t then u.val else u.inv := by
  apply (entries b D).injective
  funext i
  rw [entries_generic, substitute, MvPolynomial.aeval_X]

theorem universal_surjective :
    Function.Surjective (fun f : coordinateRing b →ₐ[K] D => push K f (universal b)) := by
  intro u
  have h : relations b ≤ RingHom.ker (substitute b u) := by
    apply (relations_le b _).mpr
    rw [substitute_generic, substitute_generic]
    exact u.val_inv
  let f := Ideal.Quotient.liftₐ (relations b) (substitute b u)
    (fun _ hz => RingHom.mem_ker.mp (h hz))
  refine ⟨f, Units.ext ?_⟩
  change change K E f (change K E π (generic b true)) = u.val
  rw [← change_comp, show f.comp π = substitute b u from Ideal.Quotient.liftₐ_comp _ _ _,
    substitute_generic]
  rfl

def model : Model K (coordinateRing b) E where
  universal := universal b
  represents _ := ⟨universal_injective b, universal_surjective b⟩

end

/-- For any finite-dimensional commutative algebra, including nonreduced
algebras, the functor of units after scalar extension is representable. -/
theorem exists_weil (E : Type) [CommRing E] [Algebra K E] [Module.Finite K E] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R), Nonempty (Model K R E) := by
  let b := Module.finBasis K E
  exact ⟨coordinateRing b, inferInstance, inferInstance, ⟨model b⟩⟩

end Liu1912.CurveWeilBase
