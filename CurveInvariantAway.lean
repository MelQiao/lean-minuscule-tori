module

public import FibreQuotient
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Diagonal invariants on a finite set of labels commute with restriction
to a principal open defined by a fixed element. A second common power
makes the numerators equivariant even if the localization has a kernel. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine

section
variable {R S J : Type} [CommRing R] [CommRing S] [Algebra R S] [Finite J]
  (b : R) [IsLocalization.Away b S]

theorem away_common_denominator (z : J → S) :
    ∃ (n : ℕ) (x : J → R), ∀ i, z i * algebraMap R S b ^ n = algebraMap R S (x i) := by
  choose n x hx using fun i => IsLocalization.Away.surj b (z i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun i => x i * b ^ (N - n i), fun i => ?_⟩
  have hi : n i ≤ N := hN (Set.mem_range_self i)
  rw [map_mul, map_pow, ← hx, mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

theorem away_common_power (x y : J → R)
    (h : ∀ i, algebraMap R S (x i) = algebraMap R S (y i)) :
    ∃ n : ℕ, ∀ i, b ^ n * x i = b ^ n * y i := by
  choose n hn using fun i => IsLocalization.Away.exists_of_eq b (h i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun i => ?_⟩
  have hi : n i ≤ N := hN (Set.mem_range_self i)
  rw [← Nat.sub_add_cancel hi, pow_add, mul_assoc, mul_assoc, hn]
end

variable (G : Type) [Group G] [Finite G] {I : Type} [MulAction G I] [Finite I]
  {A A' B B' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [Algebra A B] [Algebra A' B'] [MulSemiringAction G B] [MulSemiringAction G B']
  [SMulCommClass G A B] [SMulCommClass G A' B']

local notation "D" => (invariant G A B I)
local notation "E" => (invariant G A' B' I)

/-- The restriction of the invariant algebra is localization at the
constant tuple d. The two base rings and the restriction map on tuples
may be supplied independently, subject to the component formulas. -/
theorem invariant_away (φ : B →+* B') (b : B) (φD : D →+* E) (d : D)
    (hφ : ∀ (g : G) (x : B), φ (g • x) = g • φ x) (hb : ∀ g : G, g • b = b)
    (hl : letI := φ.toAlgebra
          IsLocalization.Away b B')
    (hD : ∀ a i, projection G i (φD a) = φ (projection G i a))
    (hd : ∀ i, projection G i d = b) :
    letI := φD.toAlgebra
    IsLocalization.Away d E := by
  let _ := φ.toAlgebra
  let _ := φD.toAlgebra
  have : IsLocalization.Away b B' := hl
  have fixed (g : G) : g • φ b = φ b := (hφ g b).symm.trans (congrArg φ (hb g))
  refine IsLocalization.Away.mk d ?_ ?_ ?_
  · have hu : IsUnit (φ b) := IsLocalization.Away.algebraMap_isUnit b
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv' (g : G) : g • v = v := by
      apply hu.mul_left_cancel
      rw [hv]
      simpa only [smul_mul', fixed, smul_one] using congrArg (g • ·) hv
    let u : E := ⟨fun _ => v, fun g => funext fun _ => hv' g⟩
    refine isUnit_iff_exists_inv.mpr ⟨u, Subtype.ext (funext fun i => ?_)⟩
    change projection G i (φD d * u) = 1
    rw [map_mul, hD, hd]
    exact hv
  · intro z
    obtain ⟨n, x, hx⟩ := away_common_denominator b (fun i => projection G i z)
    change ∀ i, projection G i z * φ b ^ n = φ (x i) at hx
    have eq (p : G × I) : φ (x (p.1 • p.2)) = φ (p.1 • x p.2) := by
      rw [← hx, hφ, ← hx, projection_smul, smul_mul', smul_pow', fixed]
    obtain ⟨m, hm⟩ := away_common_power (S := B') b (fun p : G × I => x (p.1 • p.2))
      (fun p => p.1 • x p.2) eq
    let a : D := ⟨fun i => b ^ m * x i, by
      intro g
      funext i
      change g • (b ^ m * x (g⁻¹ • i)) = b ^ m * x i
      rw [smul_mul', smul_pow', hb]
      simpa only [smul_inv_smul] using (hm (g, g⁻¹ • i)).symm⟩
    refine ⟨n + m, a, Subtype.ext (funext fun i => ?_)⟩
    change projection G i (z * φD d ^ (n + m)) = projection G i (φD a)
    rw [map_mul, map_pow, hD, hD, hd, pow_add, ← mul_assoc, hx]
    change φ (x i) * φ b ^ m = φ (b ^ m * x i)
    rw [map_mul, map_pow, mul_comm]
  · intro x y h
    have eq (i : I) : φ (projection G i x) = φ (projection G i y) := by
      rw [← hD, ← hD]
      exact congrArg (projection G i) h
    obtain ⟨m, hm⟩ := away_common_power (S := B') b (fun i => projection G i x)
      (fun i => projection G i y) eq
    refine ⟨m, Subtype.ext (funext fun i => ?_)⟩
    change projection G i (d ^ m * x) = projection G i (d ^ m * y)
    rw [map_mul, map_mul, map_pow, hd]
    exact hm i

end Liu1912.Fibre.Affine
