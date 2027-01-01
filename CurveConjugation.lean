module

public import CurveWeyl
public import CurveMonodromy
public import CurveQuotientStalk
public import CurveSupport

/-! Propagation of inertia from a single point to the entire closed
fibre, including the converse occurrence statement in Lemma 19.4(2). -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient CurveFibre Curve

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)

@[instance_reducible] def pointAction : MulAction G Y where
  smul g y := (ρ g).asIso.hom y
  one_smul y := by
    change (ρ 1).asIso.hom y = y
    rw [map_one]
    rfl
  mul_smul g k y := by
    change (ρ (g * k)).asIso.hom y = (ρ g).asIso.hom ((ρ k).asIso.hom y)
    rw [map_mul]
    rfl

def ExactInertia (y : Y) (s : G) : Prop :=
  ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s

theorem ExactInertia.move {ρ : G →* Aut Y} {y : Y} {s : G}
    (h : ExactInertia ρ y s) (g : G) :
    ExactInertia ρ ((ρ g).asIso.hom y) (g * s * g⁻¹) := by
  let _ := pointAction ρ
  exact move_stabilizer (j := y) (s := s) h g

theorem ExactInertia.square {ρ : G →* Aut Y} {y : Y} {s : G}
    (h : ExactInertia ρ y s) : s * s = 1 := by
  let _ := pointAction ρ
  have hs : s • y = y := (h s).mpr (.inr rfl)
  have hh : (s * s) • y = y := by rw [mul_smul, hs, hs]
  rcases (h _).mp hh with e | e
  · exact e
  · have eq : s = 1 := mul_left_cancel (e.trans (mul_one _).symm)
    rw [eq, mul_one]

variable {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
    (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (x : X)

/-- Give the geometric content for one point only, in weight coordinates. -/
def OneReflection (T : Table n r k) : Prop :=
  ∃ (y : Y) (s : G), f y = x ∧ T.Reflection (fun j => s • j) ∧ ExactInertia ρ y s

/-- A root reflection at every point and every root reflection attained.
The group and the simple generators are those on the given cover. -/
def AllReflections (a : Fin r → G) : Prop :=
  (∀ y : Y, f y = x → ∃ s, Table.IsReflection a s ∧ ExactInertia ρ y s) ∧
  (∀ s, Table.IsReflection a s → ∃ y : Y, f y = x ∧ ExactInertia ρ y s)

variable (hl : T.LocalData) (a : Fin r → G) (ha : ∀ i j, a i • j = T.s i j)
    {c : Fin r} {height : Fin r → ℕ} (path : T.Paths c height)
    [FaithfulSMul G (Fin n)] (one : OneReflection ρ f x T)

include hf hl ha path one in
theorem all_occur (s : G) (hs : Table.IsReflection a s) :
    ∃ y : Y, f y = x ∧ ExactInertia ρ y s := by
  obtain ⟨y, t, hy, ht, hin⟩ := one
  obtain ⟨g, _, hg⟩ := Table.conjugate_to_label a ha path hl t ht
    ((Table.reflection_iff a ha path hl s).mpr hs)
  have eq : g * t * g⁻¹ = s := FaithfulSMul.eq_of_smul_eq_smul (α := Fin n) hg
  exact ⟨(ρ g).asIso.hom y, by rw [← Scheme.Hom.comp_apply, hf, hy], eq ▸ hin.move g⟩

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsFinite f] [Finite G]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (hdim : topologicalKrullDim X = 1)
    (he : EtaleOrbit f ρ) {extra : Fin n → Fin n} (hd : T.Diagram extra)
    (hm : ∀ g : G, T.Move extra (fun j => g • j))

include π hdim he hf hl ha path one hd hm in
theorem all_of_one : AllReflections ρ f x a := by
  refine ⟨?_, all_occur ρ f hf x hl a ha path one⟩
  obtain ⟨z, t, hz, ht, hin⟩ := one
  intro y hy
  obtain ⟨g, rfl⟩ := same_fibre ρ f hf π hdim he y z (hz.trans hy.symm)
  refine ⟨g * t * g⁻¹, ?_, hin.move g⟩
  exact (Table.reflection_iff a ha path hl _).mp (Table.move_reflection hl hd g t (hm g) ht)

end Liu1912.CurveScheme
