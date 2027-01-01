module

public import CurvePairGlue
public import CurveAtlasEquiv

/-! The units on overlaps are determined by the two bases of
Kähler differentials. They obey the identity and cocycle laws. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme
open KaehlerDifferential
variable {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {I : Type} {O : I → X.Opens} (F : ∀ i, DifferentialFrame π (O i))
    {i j k : Chart O}

def subframe (i : Chart O) : DifferentialFrame π i.S where
  z := DifferentialAtlas.res i.le (F i.src).z
  basis S e hS := by
    rw [show X.presheaf.map (homOfLE e).op
        (DifferentialAtlas.res i.le (F i.src).z) =
          DifferentialAtlas.res (e.trans i.le) (F i.src).z from
            DifferentialAtlas.res_res e i.le _]
    exact (F i.src).basis _ _ hS

theorem ratio_exists (f : i ⟶ j) :
    ∃! u : Γ(X, i.S)ˣ, DifferentialAtlas.read (F j.src) ((Chart.sub f).trans j.le) u.val =
      DifferentialAtlas.read (F i.src) i.le 1 := by
  let _ := (constants π i.S).toAlgebra
  obtain ⟨a, ha⟩ := (F j.src).basis i.S ((Chart.sub f).trans j.le) i.aff
  obtain ⟨b, hb⟩ := (F i.src).basis i.S i.le i.aff
  have ee (u : Γ(X, i.S)ˣ) :
      DifferentialAtlas.read (F j.src) ((Chart.sub f).trans j.le) u.val =
      DifferentialAtlas.read (F i.src) i.le 1 ↔ a u.val = b 1 := by
    unfold DifferentialAtlas.read DifferentialAtlas.res
    rw [← ha, ← hb, one_smul, ← map_smul, smul_eq_mul, mul_one]
  simp_rw [ee]
  exact frame_unit a b

def ratio (f : i ⟶ j) : Γ(X, i.S)ˣ := (ratio_exists F f).exists.choose

theorem ratio_spec (f : i ⟶ j) :
    DifferentialAtlas.read (F j.src) ((Chart.sub f).trans j.le) (ratio F f).val =
      DifferentialAtlas.read (F i.src) i.le 1 := (ratio_exists F f).exists.choose_spec

theorem ratio_change (f : i ⟶ j) :
    letI := (constants π i.S).toAlgebra
    D ℂ Γ(X, i.S) (subframe F i).z =
      (ratio F f).val • D ℂ Γ(X, i.S) (res f (subframe F j).z) := by
  let _ := (constants π i.S).toAlgebra
  have e := (ratio_spec F f).symm
  unfold DifferentialAtlas.read at e
  rw [one_smul, ← DifferentialAtlas.res_res (Chart.sub f) j.le] at e
  exact e

theorem ratio_id (i : Chart O) : ratio F (𝟙 i) = 1 :=
  (ratio_exists F (𝟙 i)).unique (ratio_spec _ _) rfl

theorem ratio_comp (f : i ⟶ j) (g : j ⟶ k) :
    (ratio F (f ≫ g)).val = res f (ratio F g).val * (ratio F f).val := by
  let _ := (constants π i.S).toAlgebra
  apply (DifferentialAtlas.read_bijective (F k.src)
    ((Chart.sub (f ≫ g)).trans k.le) i.aff).injective
  rw [ratio_spec, ← ratio_spec F f]
  have e := DifferentialAtlas.read_restrict (ratio_spec F g) (Chart.sub f)
  rw [map_one] at e
  unfold DifferentialAtlas.read at e ⊢
  rw [one_smul] at e
  rw [mul_comm, mul_smul]
  exact congrArg (fun v => (ratio F f).val • v) e.symm

end Liu1912.Cartan.Based.PairGlue
