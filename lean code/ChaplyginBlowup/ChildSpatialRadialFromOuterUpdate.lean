import ChaplyginBlowup.OuterExactLayerHistory
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Add the measured increment to the parent's spatial envelope on
a closed interval strictly inside the two actual existence windows. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

/-- On a common closed interval, add a parent's spatial envelope
and the measured increment of its actual child. -/
theorem exists_spatial_radial_envelope_of_increment
    {parent child : Flow} {T Tparent Tchild Tbudget : ℝ} {budget : ℝ≥0∞}
    (parentSolves : SolvesOn parent Tparent) (childSolves : SolvesOn child Tchild)
    (hParent : T < Tparent) (hChild : T < Tchild) (hT : T ≤ Tbudget)
    (base step : ℝ → ℝ)
    (hBaseMeas : Measurable base) (hBaseMono : AntitoneOn base (Ioi 0))
    (hBasePos : ∀ r, 0 ≤ base r) (hBaseInt : IntegrableOn base (Ioi 0))
    (hStepMeas : Measurable step) (hStepMono : AntitoneOn step (Ioi 0))
    (hStepPos : ∀ r, 0 ≤ step r) (hStepInt : IntegrableOn step (Ioi 0))
    (hBase : ∀ (t : Icc (0:ℝ) T) (x : Space),
      ‖fderiv ℝ (parent.v t) x‖+‖fderiv ℝ (fun y => (parent.ρ t y)⁻¹) x‖ ≤ base ‖x‖)
    (hStep : ∀ (t : Icc (0:ℝ) T) (x : Space),
      ‖fderiv ℝ (fun y => child.v t y-parent.v t y) x‖+
        ‖fderiv ℝ (fun y => (child.ρ t y)⁻¹-(parent.ρ t y)⁻¹) x‖ ≤ step ‖x‖) :
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let moment (S : ℝ) (B : ℝ → ℝ) :=
      eLpNorm B 1 ν+(ENNReal.ofReal S)^(3/4:ℝ)*eLpNorm B 4 ν
    moment Tbudget base+moment Tbudget step ≤ budget →
    ∃ B : ℝ → ℝ, Measurable B ∧ AntitoneOn B (Ioi 0) ∧ (∀ r, 0 ≤ B r) ∧
      IntegrableOn B (Ioi 0) ∧ moment T B ≤ budget ∧
      ∀ (t : Icc (0:ℝ) T) (x : Space),
        ‖fderiv ℝ (child.v t) x‖+‖fderiv ℝ (fun y => (child.ρ t y)⁻¹) x‖ ≤ B ‖x‖ := by
  intro ν moment hBudget
  let B := base+step
  have hMeas : Measurable B := hBaseMeas.add hStepMeas
  have hMono : AntitoneOn B (Ioi 0) := fun r hr s hs hrs =>
    add_le_add (hBaseMono hr hs hrs) (hStepMono hr hs hrs)
  have hInt : IntegrableOn B (Ioi 0) := hBaseInt.add hStepInt
  have hSum {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm B p ν ≤ eLpNorm base p ν+eLpNorm step p ν :=
    eLpNorm_add_le hBaseMeas.aestronglyMeasurable hStepMeas.aestronglyMeasurable hp
  have hFactor : (ENNReal.ofReal T)^(3/4:ℝ) ≤ (ENNReal.ofReal Tbudget)^(3/4:ℝ) :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hT) (by norm_num)
  have hMoment : moment T B ≤ budget := calc
    _ ≤ moment Tbudget B := add_le_add le_rfl (mul_le_mul' hFactor le_rfl)
    _ ≤ eLpNorm base 1 ν+eLpNorm step 1 ν+
        (ENNReal.ofReal Tbudget)^(3/4:ℝ)*(eLpNorm base 4 ν+eLpNorm step 4 ν) :=
      add_le_add (hSum le_rfl) (mul_le_mul' le_rfl (hSum (by norm_num)))
    _ = moment Tbudget base+moment Tbudget step := by
      dsimp only [moment]
      rw [mul_add]
      ac_rfl
    _ ≤ _ := hBudget
  refine ⟨B,hMeas,hMono,fun r => add_nonneg (hBasePos r) (hStepPos r),hInt,hMoment,?_⟩
  intro t x
  let c (f : Flow) (y : Space) := (f.ρ t y)⁻¹
  have differentiable {f : Flow} {U : ℝ} (sol : SolvesOn f U) (hU : T < U) :
      DifferentiableAt ℝ (f.v t) x ∧ DifferentiableAt ℝ (c f) x := by
    have ht : (t:ℝ) ∈ Ico 0 U := ⟨t.2.1,t.2.2.trans_lt hU⟩
    have vSmooth := sol.smoothV.comp_contDiff (f := fun y : Space => ((t:ℝ),y))
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨ht,mem_univ y⟩)
    have ρSmooth := sol.smoothRho.comp_contDiff (f := fun y : Space => ((t:ℝ),y))
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨ht,mem_univ y⟩)
    exact ⟨vSmooth.differentiable (by simp) x,
      (ρSmooth.differentiable (by simp) x).inv (sol.positiveRho t ht x).ne'⟩
  have old := differentiable parentSolves hParent
  have next := differentiable childSolves hChild
  have gradient_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f g : Space → E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
      ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ g x‖+‖fderiv ℝ (fun y => f y-g y) x‖ := by
    have diff := fderiv_fun_sub hf hg
    rw [show fderiv ℝ f x = fderiv ℝ g x+fderiv ℝ (fun y => f y-g y) x from
      (eq_add_of_sub_eq diff.symm).trans (add_comm _ _)]
    exact norm_add_le _ _
  have hVel := gradient_le next.1 old.1
  have hSound := gradient_le next.2 old.2
  calc
    _ ≤ (‖fderiv ℝ (parent.v t) x‖+
          ‖fderiv ℝ (fun y => child.v t y-parent.v t y) x‖)+
        (‖fderiv ℝ (c parent) x‖+‖fderiv ℝ (fun y => c child y-c parent y) x‖) :=
      add_le_add hVel hSound
    _ = (‖fderiv ℝ (parent.v t) x‖+‖fderiv ℝ (c parent) x‖)+
        (‖fderiv ℝ (fun y => child.v t y-parent.v t y) x‖+
          ‖fderiv ℝ (fun y => c child y-c parent y) x‖) := by ac_rfl
    _ ≤ base ‖x‖+step ‖x‖ := add_le_add (hBase t x) (hStep t x)
    _ = B ‖x‖ := rfl

/-- The same physical child inherits the sum of the parent's spatial
envelope and the measured layer increment, with both radial moments. -/
theorem ExactOuterLayerUpdate.exists_child_spatial_radial_envelope
    {μ z K cost T Tbudget : ℝ} {q n : ℕ} {budget : ℝ≥0∞}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
    (update : ExactOuterLayerUpdate q K cost parent child)
    (hParent : T < parent.target+6*outerSlowWidth z n/μ)
    (hChild : T < child.target+6*outerSlowWidth z (n+1)/μ)
    (hT : T ≤ Tbudget)
    (base : ℝ → ℝ) (hBaseMeas : Measurable base)
    (hBaseMono : AntitoneOn base (Ioi 0)) (hBasePos : ∀ r, 0 ≤ base r)
    (hBaseInt : IntegrableOn base (Ioi 0))
    (hBase : ∀ (t : Icc (0:ℝ) T) (x : Space),
      ‖fderiv ℝ (parent.flow.v t) x‖+‖fderiv ℝ (fun y => (parent.flow.ρ t y)⁻¹) x‖ ≤ base ‖x‖)
    (hStepMeas : Measurable ((2:ℝ) • update.envelope))
    (hStepMono : AntitoneOn ((2:ℝ) • update.envelope) (Ioi 0)) :
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let moment (S : ℝ) (B : ℝ → ℝ) :=
      eLpNorm B 1 ν+(ENNReal.ofReal S)^(3/4:ℝ)*eLpNorm B 4 ν
    moment Tbudget base+moment Tbudget ((2:ℝ) • update.envelope) ≤ budget →
    ∃ B : ℝ → ℝ, Measurable B ∧ AntitoneOn B (Ioi 0) ∧ (∀ r, 0 ≤ B r) ∧
      IntegrableOn B (Ioi 0) ∧ moment T B ≤ budget ∧
      ∀ (t : Icc (0:ℝ) T) (x : Space),
        ‖fderiv ℝ (child.flow.v t) x‖+‖fderiv ℝ (fun y => (child.flow.ρ t y)⁻¹) x‖ ≤ B ‖x‖ := by
  intro ν moment hBudget
  have hPos (r : ℝ) : 0 ≤ ((2:ℝ) • update.envelope) r :=
    mul_nonneg zero_le_two (update.nonnegative r)
  have hInt : IntegrableOn ((2:ℝ) • update.envelope) (Ioi 0) :=
    update.integrable.const_mul 2
  have hPoint (t : Icc (0:ℝ) T) (x : Space) :
      ‖fderiv ℝ (fun y => child.flow.v t y-parent.flow.v t y) x‖+
        ‖fderiv ℝ (fun y => (child.flow.ρ t y)⁻¹-(parent.flow.ρ t y)⁻¹) x‖ ≤
      ((2:ℝ) • update.envelope) ‖x‖ :=
    (update.radialGradient t ⟨t.2.1,t.2.2.trans_lt hChild⟩ x).trans
      (le_mul_of_one_le_left (update.nonnegative ‖x‖) (by norm_num))
  exact exists_spatial_radial_envelope_of_increment parent.solves child.solves hParent hChild hT
    base ((2:ℝ) • update.envelope) hBaseMeas hBaseMono hBasePos hBaseInt
    hStepMeas hStepMono hPos hInt hBase hPoint hBudget

end ChaplyginBlowup.Acoustic
