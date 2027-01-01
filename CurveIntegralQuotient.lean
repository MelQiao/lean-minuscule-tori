module

public import CurveRelabel
public import CurveMinActual

/-! Use X = Hom(ℤΦ,ℤ) and its integral minuscule labels. The
scheme used in the local proof already represents the quotient
for these labels. In particular (19.11) holds on actual divisors. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory Limits CurveScheme CurveFibre CurveQuotient
open FreeAbelianGroup

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
    {B : P.Base} {n r : ℕ} [NeZero n] {m : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r m}
    [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
    (c : Numbered B ι T) (h : T.Checked)
    {X Y : Scheme.{0}} (ρ : GroupOf η →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    [Finite (GroupOf η)] [IsAffineHom f]

@[instance_reducible] def natural : MulAction (GroupOf η) (Integral P) :=
  MulAction.compHom (Integral P) (symmetries η)

local notation "ell" => (toBase ρ f hf (Fin n))

theorem integral_quotient :
    letI := labelAction η c h
    letI := natural η
    letI := Finite.of_equiv (Fin n) (integralLabels c h)
    Nonempty (IsColimit (Cofork.ofπ (Coequalizer.relabelProjection ρ f hf (integralLabels c h))
      (Coequalizer.relabel_diagonal ρ f hf (integralLabels c h)
        (integral_label_equivariant c h η)))) ∧
    ∃! z : quotient ρ f hf (Integral P) ≅ quotient ρ f hf (Fin n),
      z.hom ≫ ell = toBase ρ f hf (Integral P) ∧
        ∀ a, label ρ f hf a ≫ z.hom = relabel ρ f hf (integralLabels c h) a := by
  let _ := labelAction η c h
  let _ := natural η
  have := Finite.of_equiv (Fin n) (integralLabels c h)
  exact ⟨Coequalizer.relabel_quotient ρ f hf _ (integral_label_equivariant c h η),
    relabel_iso ρ f hf _ (integral_label_equivariant c h η)⟩

variable {x : X} (y : Y) (hy : f y = x)

def point (a : Integral P) :
    letI := labelAction η c h
    Points ell x :=
  letI := labelAction η c h
  ⟨relabel ρ f hf (integralLabels c h) a y,
    (congrArg (fun k : Y ⟶ X => k y) (relabel_base ρ f hf (integralLabels c h) a)).trans hy⟩

def integralDivisor :
    letI := labelAction η c h
    Words (Integral P) →+ Words (Points ell x) :=
  map (point η c h ρ f hf y hy)

theorem point_label (i : Fin n) :
    letI := labelAction η c h
    point η c h ρ f hf y hy (integralLabels c h i) = mark ρ f hf y hy i := by
  let _ := labelAction η c h
  apply Subtype.ext
  exact congrArg (fun k : Y ⟶ quotient ρ f hf (Fin n) => k y)
    (relabel_apply ρ f hf (integralLabels c h) i)

theorem integral_divisor (w : Words (Fin n)) :
    letI := labelAction η c h
    integralDivisor η c h ρ f hf y hy (rename c h w) = divisor ρ f hf y hy w := by
  let _ := labelAction η c h
  refine on_letters ((integralDivisor η c h ρ f hf y hy).comp (rename c h)) (divisor ρ f hf y hy)
    ?_ w
  intro i
  simp only [AddMonoidHom.comp_apply, integralDivisor, rename, map_of_apply, point_label, divisor]

theorem integral_rel_image :
    letI := labelAction η c h
    (value P).ker.map (integralDivisor η c h ρ f hf y hy) =
      T.data.rel.map (divisor ρ f hf y hy) := by
  let _ := labelAction η c h
  ext d
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨m, rfl⟩ := rename_surjective c h w
    exact ⟨m, (rename_zero c h m).mp hw, (integral_divisor η c h ρ f hf y hy m).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨rename c h m, (rename_zero c h m).mpr hm, integral_divisor η c h ρ f hf y hy m⟩

theorem integral_move (g : GroupOf η) (hg : f ((ρ g).asIso.hom y) = x) (w : Words (Integral P)) :
    integralDivisor η c h ρ f hf ((ρ g).asIso.hom y) hg (translate η g w) =
      integralDivisor η c h ρ f hf y hy w := by
  let _ := labelAction η c h
  obtain ⟨m, rfl⟩ := rename_surjective c h w
  rw [← translate_rename η c h g (g • ·) (fun _ => rfl), integral_divisor, integral_divisor,
    divisor_move]

end Liu1912.Cartan.Based.Xmin
