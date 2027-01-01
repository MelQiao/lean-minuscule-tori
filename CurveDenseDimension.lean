module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! A dense open in a locally Noetherian Jacobson scheme detects dimension
at most one. In particular the dimension bound on a compactification of a
quasi-finite cover of a curve need not be imposed separately. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- A dense open meets every irreducible component at its generic point. -/
theorem minimal_mem_dense_open {s : Set (PrimeSpectrum R)} (ho : IsOpen s) (hd : Dense s)
    (p : PrimeSpectrum R) (hp : IsMin p) : p ∈ s := by
  by_contra hn
  let F := minimalPrimes R \ {p.asIdeal}
  let Z := ⋃ q ∈ F, PrimeSpectrum.zeroLocus (q : Set R)
  have hz : IsClosed Z := (minimalPrimes.finite_of_isNoetherianRing R).sdiff.isClosed_biUnion
    fun q _ => PrimeSpectrum.isClosed_zeroLocus (q : Set R)
  have hsub : s ⊆ Z := by
    intro r hr
    obtain ⟨q, hq, hqr⟩ := Ideal.exists_minimalPrimes_le (J := r.asIdeal) bot_le
    refine Set.mem_iUnion₂.mpr ⟨q, ⟨hq, ?_⟩, hqr⟩
    rintro (rfl : q = p.asIdeal)
    exact hn (((PrimeSpectrum.le_iff_specializes p r).mp hqr).mem_open ho hr)
  obtain ⟨q, hq, hqp⟩ := Set.mem_iUnion₂.mp (show p ∈ Z from closure_minimal hsub hz (hd p))
  have hle : (⟨q, hq.1.isPrime⟩ : PrimeSpectrum R) ≤ p := hqp
  exact hq.2 (le_antisymm (show q ≤ p.asIdeal from hqp) (hp hle))

/-- A prime of height at least two contains infinitely many height-one
primes, by prime avoidance and the principal ideal theorem. Only finitely
many such primes can be omitted from a dense open. -/
theorem dimension_ring_of_dense_open {s : Set (PrimeSpectrum R)} (ho : IsOpen s) (hd : Dense s)
    (hs : ∀ p ∈ s, IsMin p ∨ IsMax p) : ringKrullDim R ≤ 1 := by
  let I := PrimeSpectrum.vanishingIdeal sᶜ
  have hz : PrimeSpectrum.zeroLocus (I : Set R) = sᶜ :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure _).trans ho.isClosed_compl.closure_eq
  have hlow (q : Ideal R) [q.IsPrime] (hq : I ≤ q) : 1 ≤ q.height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff]
    intro hmin
    let p : PrimeSpectrum R := ⟨q, inferInstance⟩
    have hp : p ∈ sᶜ := by rw [← hz]; exact hq
    exact hp (minimal_mem_dense_open ho hd p (PrimeSpectrum.isMin_iff.mpr hmin))
  have hbound (r : PrimeSpectrum R) : r.asIdeal.height ≤ 1 := by
    by_contra! hr
    let F := (minimalPrimes R ∪ I.minimalPrimes) ∩ {q | q.height ≤ 1}
    have hf : F.Finite := ((minimalPrimes.finite_of_isNoetherianRing R).union
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R I)).inter_of_left _
    have ha : ¬ (r.asIdeal : Set R) ⊆ ⋃ q ∈ F, (q : Set R) := by
      rw [Ideal.subset_union_prime_finite hf (f := fun q => q) ⊥ ⊥
        (fun q h _ _ => h.1.elim (fun e => e.isPrime) (fun e => e.isPrime))]
      rintro ⟨q, hq, h⟩
      exact hr.not_ge ((Ideal.height_mono h).trans hq.2)
    obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp ha
    obtain ⟨q, hq, hqr⟩ := Ideal.exists_minimalPrimes_le
      (r.asIdeal.span_singleton_le_iff_mem.mpr ha)
    have := hq.isPrime
    have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq
    have havoid : q ∉ minimalPrimes R ∪ I.minimalPrimes :=
      fun h => ha' (Set.mem_iUnion₂.mpr ⟨q, ⟨h, h1⟩, q.span_singleton_le_iff_mem.mp hq.1.2⟩)
    let p : PrimeSpectrum R := ⟨q, inferInstance⟩
    have hp : p ∈ s := by
      by_contra he
      have hi : I ≤ q := show p ∈ PrimeSpectrum.zeroLocus (I : Set R) by rw [hz]; exact he
      refine havoid (.inr ⟨⟨inferInstance, hi⟩, ?_⟩)
      intro b hb hbq
      have := hb.1
      exact (Ideal.eq_of_le_of_height_le b hbq (h1.trans (hlow b hb.2))).ge
    have hm := (hs p hp).resolve_left (fun e => havoid (.inl (PrimeSpectrum.isMin_iff.mp e)))
    exact hr.not_ge ((Ideal.height_mono ((PrimeSpectrum.asIdeal_le_asIdeal r p).mpr
      (hm (show p ≤ r from hqr)))).trans h1)
  apply Order.krullDim_le_one_iff.mpr
  intro p
  refine or_iff_not_imp_left.mpr fun hm q hpq => ?_
  have hl : 1 ≤ p.asIdeal.height := Order.one_le_iff_ne_zero.mpr
    (Ideal.height_eq_zero_iff.not.mpr (PrimeSpectrum.isMin_iff.not.mp hm))
  exact (Ideal.eq_of_le_of_height_le p.asIdeal (show p.asIdeal ≤ q.asIdeal from hpq)
    ((hbound q).trans hl)).ge

variable {X Y V : Scheme.{0}}

attribute [local instance] specializationOrder in
/-- A scheme has dimension at most one iff it admits no two consecutive
strict specializations. -/
theorem dimension_iff_specializes (Y : Scheme.{0}) :
    topologicalKrullDim Y ≤ 1 ↔ ∀ x y z : Y, x ⤳ y → y ⤳ z → x = y ∨ y = z := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
    Order.krullDim_le_one_iff]
  constructor
  · intro h x y z hxy hyz
    rcases h y with hm | hm
    · exact .inr (le_antisymm (hm (b := z) hyz) hyz)
    · exact .inl (le_antisymm (hm (b := x) hxy) hxy)
  · intro h y
    refine or_iff_not_imp_left.mpr fun hm x hx => ?_
    obtain ⟨z, hz⟩ := not_isMin_iff.mp hm
    exact ((h x y z hx hz.le).resolve_right hz.ne').le

theorem dimension_of_quasi_finite (p : V ⟶ X) [LocallyQuasiFinite p]
    (hdim : topologicalKrullDim X ≤ 1) : topologicalKrullDim V ≤ 1 := by
  have inj (u v : V) (h : u ⤳ v) (e : p u = p v) : u = v := by
    have : DiscreteTopology (p ⁻¹' {p v}) :=
      isDiscrete_iff_discreteTopology.mp (p.isDiscrete_preimage_singleton (p v))
    have hs : (⟨u, e⟩ : p ⁻¹' {p v}) ⤳ ⟨v, rfl⟩ := (subtype_specializes_iff _ _).mpr h
    exact congrArg Subtype.val hs.eq
  refine (dimension_iff_specializes V).mpr fun u v w huv hvw =>
    ((dimension_iff_specializes X).mp hdim _ _ _ (huv.map p.continuous)
      (hvw.map p.continuous)).imp (inj _ _ huv) (inj _ _ hvw)

/-- In a Jacobson scheme a nongeneric point of a one-dimensional open
is closed in the ambient scheme as well. -/
theorem closed_of_strict_specialization [JacobsonSpace Y] (i : V ⟶ Y) [IsOpenImmersion i]
    (hV : topologicalKrullDim V ≤ 1) {x y : Y} (hy : y ∈ Set.range i) (h : x ⤳ y) (hn : x ≠ y) :
    IsClosed {y} := by
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨u, rfl⟩ := h.mem_open i.isOpenEmbedding.isOpen_range ⟨v, rfl⟩
  have huv : u ⤳ v := i.isOpenEmbedding.isInducing.specializes_iff.mp h
  change v ∈ i ⁻¹' closedPoints Y
  rw [i.isOpenEmbedding.preimage_closedPoints]
  change IsClosed {v}
  apply closure_eq_iff_isClosed.mp
  refine Set.Subset.antisymm (fun w hw => ?_) subset_closure
  exact ((dimension_iff_specializes V).mp hV u v w huv
    (specializes_iff_mem_closure.mpr hw) |>.resolve_left (fun e => hn (congrArg i e))).symm

/-- A one-dimensional dense open detects the ambient dimension, even if
the ambient scheme is reducible or nonreduced. -/
theorem dimension_of_dense_open [JacobsonSpace Y] [IsLocallyNoetherian Y]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hV : topologicalKrullDim V ≤ 1) : topologicalKrullDim Y ≤ 1 := by
  refine (dimension_iff_specializes Y).mpr fun x y z hxy hyz => ?_
  obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let j := hU.fromSpec
  let s : Set (PrimeSpectrum Γ(Y, U)) := j ⁻¹' Set.range i
  have ho : IsOpen s := i.isOpenEmbedding.isOpen_range.preimage j.continuous
  have hd : Dense s := Dense.preimage hi j.isOpenEmbedding.isOpenMap
  have hdim : topologicalKrullDim (Spec Γ(Y, U)) ≤ 1 := by
    change topologicalKrullDim (PrimeSpectrum Γ(Y, U)) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    apply dimension_ring_of_dense_open ho hd
    intro p hp
    refine or_iff_not_imp_left.mpr fun hm => ?_
    obtain ⟨q, hq⟩ := not_isMin_iff.mp hm
    have hcl := closed_of_strict_specialization i hV (x := j q) (y := j p) hp
      (((PrimeSpectrum.le_iff_specializes _ _).mp hq.le).map j.continuous)
      (fun e => hq.ne (j.isOpenEmbedding.injective e))
    have hh : p ∈ j ⁻¹' closedPoints Y := hcl
    rw [j.isOpenEmbedding.preimage_closedPoints] at hh
    exact PrimeSpectrum.isMax_iff.mpr ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hh)
  obtain ⟨r, rfl⟩ : z ∈ Set.range j := ⟨hU.primeIdealOf ⟨z, hz⟩, hU.fromSpec_primeIdealOf _⟩
  obtain ⟨q, rfl⟩ := hyz.mem_open j.isOpenEmbedding.isOpen_range ⟨r, rfl⟩
  obtain ⟨p, rfl⟩ := hxy.mem_open j.isOpenEmbedding.isOpen_range ⟨q, rfl⟩
  exact ((dimension_iff_specializes _).mp hdim p q r
    (j.isOpenEmbedding.isInducing.specializes_iff.mp hxy)
    (j.isOpenEmbedding.isInducing.specializes_iff.mp hyz)).imp (congrArg j) (congrArg j)

end Liu1912.CurveScheme
