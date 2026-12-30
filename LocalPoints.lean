module

public import Descent
public import Surjection

/-! Transport from the affine K-points of a split-over-L torus and its source.
All hypotheses on the morphism are identities on coordinate rings. -/

@[expose] public section
noncomputable section
namespace Liu1912
open Quadratic Branch FreeAbelianGroup TensorProduct
variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} {b : Branch B}
variable {A R : Type} [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
variable {P : Type} [AddCommGroup P]

/-- P is the given group of K-points, written additively. The last condition
says that each character monomial respects its multiplication. -/
structure AffineTorus (b : Branch B) (A : Type) [CommRing A] [Algebra K A]
    (P : Type) [AddCommGroup P] where
  chart : Chart A b.act
  points : P ≃ (A →ₐ[K] K)
  character : ∀ p q χ,
    Quadratic.extend (points (p + q)) (chart.split (mon _ χ)) =
      Quadratic.extend (points p) (chart.split (mon _ χ)) *
      Quadratic.extend (points q) (chart.split (mon _ χ))

namespace AffineTorus
variable (T : AffineTorus b A P)

def identify : P ≃+ b.torus disc where
  toEquiv := T.points.trans T.chart.rational
  map_add' p q := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro χ
    exact Additive.ext (Units.ext (T.character p q χ))

def integral : AddSubgroup P where
  carrier := {p | ∀ χ, (Quadratic.extend (T.points p) (T.chart.split (mon _ χ))).order = 0}
  zero_mem' := by
    intro χ
    change b.orders disc (T.identify 0) χ = 0
    rw [map_zero, map_zero]; rfl
  add_mem' := by
    intro x y hx hy χ
    change b.orders disc (T.identify (x + y)) χ = 0
    rw [map_add, map_add, Pi.add_apply]
    exact (congrArg₂ (· + ·) (hx χ) (hy χ)).trans (zero_add _)
  neg_mem' := by
    intro x hx χ
    change b.orders disc (T.identify (-x)) χ = 0
    rw [map_neg, map_neg, Pi.neg_apply]
    exact (congrArg Neg.neg (hx χ)).trans neg_zero

theorem integral_iff (p : P) :
    p ∈ T.integral ↔ T.identify p ∈ (b.orders disc).ker := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  rfl

theorem integral_image :
    T.integral.map T.identify.toAddMonoidHom = (b.orders disc).ker := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact (T.integral_iff p).mp hp
  · intro a ha
    obtain ⟨p, rfl⟩ := T.identify.surjective a
    exact ⟨p, (T.integral_iff p).mpr ha, rfl⟩

def quotient : (P ⧸ T.integral) ≃+ b.Q disc :=
  QuotientAddGroup.congr _ _ T.identify T.integral_image

theorem quotient_mk (p : P) :
    T.quotient (QuotientAddGroup.mk' T.integral p) = b.reduce disc (T.identify p) := by
  rfl

end AffineTorus

/-- Scalar extension of pullback on regular functions. -/
def pull (φ : A →ₐ[K] R) : Split A →ₐ[L] Split R :=
  Algebra.TensorProduct.map (AlgHom.id L L) φ

theorem natural (φ : A →ₐ[K] R) (p : R →ₐ[K] K) (z : Split A) :
    Quadratic.extend (p.comp φ) z = Quadratic.extend p (pull φ z) := by
  have h : Quadratic.extend (p.comp φ) = (Quadratic.extend p).comp (pull φ) := by
    apply Algebra.TensorProduct.ext'
    intro l x
    rw [AlgHom.comp_apply, pull, Algebra.TensorProduct.map_tmul, extend_pure, extend_pure]
    rfl
  exact DFunLike.congr_fun h z

def exponents (χ : characters B) : Words (Fin n) :=
  ∑ j, evaluate j χ • of j

abbrev Source (b : Branch B) (R : Type) [CommRing R] [Algebra K R] :=
  Chart R (⇑(map b.s))

namespace Source
variable (S : Source b R)

def tuple (p : R →ₐ[K] K) (j : Fin n) : U := (S.rational p).val (of j)

theorem equivariant (p : R →ₐ[K] K) (j : Fin n) :
    S.tuple p (b.s j) = sigma (S.tuple p j) := by
  have h := (S.rational p).property (of j)
  rw [map_of_apply] at h
  exact h

theorem all_tuples (f : Fin n → U) (hf : ∀ j, f (b.s j) = sigma (f j)) :
    ∃ p : R →ₐ[K] K, S.tuple p = f := by
  have he (m) : lift f (map b.s m) = sigma (lift f m) := by
    refine on_letters ((lift f).comp (map b.s)) (sigma.comp (lift f)) ?_ m
    intro x
    simp [hf]
  obtain ⟨p, hp⟩ := S.rational.surjective ⟨lift f, he⟩
  refine ⟨p, ?_⟩
  funext j
  rw [tuple, hp]
  exact lift_apply_of _ _

end Source

/-- In the split coordinate rings a character pulls back to its monomial
of pairings with the minuscule weights. -/
structure Transfer (T : AffineTorus b A P) (S : Source b R) where
  phi : A →ₐ[K] R
  monomial : ∀ χ, pull phi (T.chart.split (mon _ χ)) = S.split (mon _ (exponents χ))

namespace Transfer
variable {T : AffineTorus b A P} {S : Source b R} (F : Transfer T S)

def onPoints (p : R →ₐ[K] K) : P := T.points.symm (p.comp F.phi)

theorem product_formula (p : R →ₐ[K] K) :
    T.identify (F.onPoints p) = b.product disc (S.tuple p) (S.equivariant p) := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro χ
  change T.chart.eval (Quadratic.extend (T.points (F.onPoints p))) χ =
    ∑ j, evaluate j χ • (S.rational p).val (of j)
  rw [onPoints, Equiv.apply_symm_apply]
  have he : T.chart.eval (Quadratic.extend (p.comp F.phi)) χ =
      (S.rational p).val (exponents χ) := by
    apply Additive.ext
    apply Units.ext
    rw [Chart.eval_val, natural, F.monomial]
    rfl
  rw [he, exponents, map_sum]
  simp only [map_zsmul]

theorem point_surjective (H : Frame B b.s) : Function.Surjective F.onPoints := by
  intro a
  obtain ⟨p, hp⟩ := S.all_tuples (Frame.sectionMap b disc H (T.identify a))
    (Frame.section_equivariant b disc H (T.identify a))
  refine ⟨p, T.identify.injective ?_⟩
  rw [F.product_formula]
  exact (congrArg (fun f : Fin n → U => fun χ : characters B =>
    ∑ j, evaluate j χ • f j) hp |> fun he =>
      Subtype.ext (AddMonoidHom.ext (fun χ => congrFun he χ)) :
        b.product disc (S.tuple p) (S.equivariant p) =
        b.product disc _ (Frame.section_equivariant b disc H (T.identify a))).trans
    (Frame.section_product b disc H (T.identify a))

/-- The diagram defining the local divisor homomorphism on K-points. -/
def Induces (ψ : b.Div →+ (P ⧸ T.integral)) : Prop :=
  ∀ (p : R →ₐ[K] K) (d : b.Div), (∀ j, ord (S.tuple p j) = b.pullOrder d j) →
    ψ d = QuotientAddGroup.mk' T.integral (F.onPoints p)

theorem exists_unique : ∃! ψ, F.Induces ψ := by
  let ψ := T.quotient.symm.toAddMonoidHom.comp (b.psi disc)
  have hψ : F.Induces ψ := by
    intro p d hd
    apply T.quotient.injective
    change T.quotient (T.quotient.symm (b.psi disc d)) = _
    rw [AddEquiv.apply_symm_apply, T.quotient_mk, F.product_formula]
    exact (b.descent disc d _ (S.equivariant p) hd).symm
  refine ⟨ψ, hψ, ?_⟩
  intro g hg
  apply AddMonoidHom.ext
  intro d
  obtain ⟨f, hf, hd⟩ := b.realize disc d
  obtain ⟨p, hp⟩ := S.all_tuples f hf
  subst f
  exact (hg p d hd).trans (hψ p d hd).symm

theorem exactness (H : Frame B b.s) (ψ : b.Div →+ (P ⧸ T.integral)) (hψ : F.Induces ψ) :
    Function.Surjective ψ ∧ ψ.ker = B.data.rel.map b.push := by
  constructor
  · intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective T.integral q
    obtain ⟨p, rfl⟩ := F.point_surjective H a
    obtain ⟨d, ⟨hd, _⟩, _⟩ := divisor b (S.tuple p) (S.equivariant p)
    exact ⟨d, hψ p d hd⟩
  · rw [← b.kernel disc]
    apply SetLike.ext
    intro d
    obtain ⟨f, hf, hd⟩ := b.realize disc d
    obtain ⟨p, hp⟩ := S.all_tuples f hf
    subst f
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hψ p d hd,
      ← T.quotient.injective.eq_iff, map_zero, T.quotient_mk,
      F.product_formula, b.descent disc d _ (S.equivariant p) hd]

def Result : Prop :=
  Function.Surjective F.onPoints ∧
  (∃! ψ, F.Induces ψ) ∧
  ∀ ψ, F.Induces ψ → Function.Surjective ψ ∧ ψ.ker = B.data.rel.map b.push

theorem assemble (simple : ∀ i, Frame B (B.s i)) : F.Result := by
  obtain ⟨H⟩ := Frame.all b simple
  exact ⟨F.point_surjective H, F.exists_unique, F.exactness H⟩

end Transfer

theorem D4.local_result {b : Branch D4.table} {T : AffineTorus b A P} {S : Source b R}
    (F : Transfer T S) : F.Result := F.assemble Frame.D4Frame

theorem E6.local_result {b : Branch E6.table} {T : AffineTorus b A P} {S : Source b R}
    (F : Transfer T S) : F.Result := F.assemble Frame.E6Frame

end Liu1912
