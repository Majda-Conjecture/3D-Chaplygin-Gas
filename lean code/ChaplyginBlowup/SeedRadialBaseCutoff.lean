import ChaplyginBlowup.SeedCutoffRatio
import ChaplyginBlowup.SeedBase
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The seed's cutoff is the radial argument in the supplement, and the
compact base field is the curl of the actual localized linear potential. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

def seedBaseCutoff (x : Space) : ℝ := seedCutoffStep (‖x‖^2-1)

theorem seedBaseCutoff_even (x : Space) : seedBaseCutoff (-x) = seedBaseCutoff x := by
  simp only [seedBaseCutoff,norm_neg]

theorem seedBaseCutoff_one {x : Space} (hx : ‖x‖ ≤ 1) : seedBaseCutoff x = 1 :=
  seedCutoffStep_one (sub_nonpos.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2))

theorem seedBaseCutoff_zero {x : Space} (hx : 2 ≤ ‖x‖^2) : seedBaseCutoff x = 0 :=
  seedCutoffStep_zero (by linarith)

theorem seedBaseCutoff_range (x : Space) : seedBaseCutoff x ∈ Icc (0:ℝ) 1 :=
  seedCutoffStep_range _

theorem seedBaseCutoff_compactSupport : HasCompactSupport seedBaseCutoff := by
  have hs : Function.support seedBaseCutoff ⊆ Metric.closedBall (0:Space) (Real.sqrt 2) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (Real.le_sqrt (norm_nonneg x) (by norm_num)).mpr
    exact le_of_not_gt fun hg => hx (seedBaseCutoff_zero hg.le)
  exact (isCompact_closedBall 0 (Real.sqrt 2)).of_isClosed_subset isClosed_closure
    (closure_minimal hs Metric.isClosed_closedBall)

private def baseCutoffArgument (x : Space) : ℝ := ‖x‖^2-1

private theorem baseCutoffArgument_smooth : ContDiff ℝ ∞ baseCutoffArgument :=
  (contDiff_norm_sq ℝ).sub contDiff_const

private theorem baseCutoffArgument_jet (x : Space) (hx : ‖x‖ ≤ 2) (j : ℕ) (hj : 0 < j) :
    ‖iteratedFDeriv ℝ j baseCutoffArgument x‖ ≤ 4*(j.factorial:ℝ)^2 := by
  let L : Space →L[ℝ] (Space →L[ℝ] ℝ) := (2:ℝ) • innerSL ℝ
  have hD : fderiv ℝ baseCutoffArgument = (L : Space → Space →L[ℝ] ℝ) := by
    funext y
    change fderiv ℝ (fun x : Space => ‖x‖^2-1) y = L y
    rw [fderiv_sub_const,fderiv_norm_sq_apply]
    simp [L,two_smul]
  have hL : ‖L‖ ≤ 2 := by
    refine opNorm_le_bound L zero_le_two ?_
    intro y
    refine opNorm_le_bound (L y) (by positivity) ?_
    intro z
    have he : L y z = (2:ℝ)*inner ℝ y z := calc
      _ = fderiv ℝ baseCutoffArgument y z :=
        congrArg (fun A : Space → Space →L[ℝ] ℝ => A y z) hD.symm
      _ = _ := by
        change fderiv ℝ (fun x : Space => ‖x‖^2-1) y z = _
        rw [fderiv_sub_const,fderiv_norm_sq_apply]
        simp [two_nsmul,two_smul,innerSL_apply_apply,two_mul]
    rw [he,norm_mul,show ‖(2:ℝ)‖ = 2 by norm_num,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y z) zero_le_two
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [← norm_iteratedFDeriv_fderiv,hD]
  cases k with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      apply (L.le_of_opNorm_le hL x).trans
      norm_num
      linarith only [hx]
  | succ k =>
      rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (L : Space → Space →L[ℝ] ℝ) = fun _ => L from
        funext fun _ => L.fderiv]
      cases k with
      | zero =>
          rw [norm_iteratedFDeriv_zero]
          exact hL.trans (by norm_num)
      | succ k =>
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
          positivity

theorem gevrey_two_of_radial_argument {F : ℝ → ℝ} (hF : GevreyTwo F)
    (hFar : ∀ s : ℝ, 3 ≤ s → F s = 0) :
    GevreyTwo (fun x : Space => F (‖x‖^2-1)) := by
  obtain ⟨A,R,hA,hR,hJet⟩ := hF.estimates
  have hS := hF.smooth
  refine ⟨hS.comp baseCutoffArgument_smooth,A,1*(4*R+2),hA,by positivity,?_⟩
  intro n x
  by_cases hx : ‖x‖ ≤ 2
  · have hn : (n:WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    exact EulerGevreyComposition.norm_iteratedFDeriv_comp_gevrey_at baseCutoffArgument F n x
      (baseCutoffArgument_smooth.contDiffAt.of_le hn) (hS.contDiffAt.of_le hn)
      A 4 1 R hA (by norm_num) zero_le_one hR (fun j _ => hJet j _)
      (fun j hj _ => by simpa only [one_pow,mul_one] using baseCutoffArgument_jet x hx j hj)
  · have hN : ∀ᶠ y in 𝓝 x, 2 < ‖y‖ :=
      (continuous_norm.continuousAt.tendsto) (Ioi_mem_nhds (lt_of_not_ge hx))
    have hZ : (fun y : Space => F (‖y‖^2-1)) =ᶠ[𝓝 x] (0 : Space → ℝ) := by
      filter_upwards [hN] with y hy
      have h : (2:ℝ)^2 ≤ ‖y‖^2 := pow_le_pow_left₀ (by norm_num) hy.le 2
      exact hFar (‖y‖^2-1) (by linarith only [h])
    rw [(hZ.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero]; positivity
    | succ n =>
        change ‖iteratedFDeriv ℝ (n+1) (fun _ : Space => (0:ℝ)) x‖ ≤ _
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero]
        positivity

theorem seedBaseCutoff_gevrey : GevreyTwo seedBaseCutoff :=
  gevrey_two_of_radial_argument seedCutoffStep_gevrey
    (fun _ hs => seedCutoffStep_zero (by linarith only [hs]))

def seedBaseField (X : ℝ) : Space → Space :=
  VectorPotential.localized seedBaseCutoff (baseMatrix X)

theorem seedBaseField_contDiff (X : ℝ) : ContDiff ℝ ∞ (seedBaseField X) :=
  VectorPotential.localized_smooth seedBaseCutoff_gevrey.smooth _

theorem seedBaseField_divergence (X : ℝ) (x : Space) : divergence (seedBaseField X) x = 0 :=
  VectorPotential.localized_divergence seedBaseCutoff_gevrey.smooth _ x

theorem seedBaseField_odd (X : ℝ) (x : Space) : seedBaseField X (-x) = -seedBaseField X x :=
  VectorPotential.localized_odd seedBaseCutoff_gevrey.smooth seedBaseCutoff_even _ x

theorem seedBaseField_compactSupport (X : ℝ) : HasCompactSupport (seedBaseField X) :=
  VectorPotential.localized_compact seedBaseCutoff_compactSupport _

theorem seedBaseField_center (X : ℝ) :
    fderiv ℝ (seedBaseField X) 0 = baseMatrix X ∧
      curl (seedBaseField X) 0 = !₂[(X^2)⁻¹, 0, -1] := by
  apply base_center _ X
  have hBall := Metric.ball_mem_nhds (0:Space) (zero_lt_one : (0:ℝ) < 1)
  exact Filter.mem_of_superset hBall fun x hx =>
    seedBaseCutoff_one (by simpa only [Metric.mem_ball,dist_zero_right] using
      (show dist x 0 < 1 from hx).le)

end ChaplyginBlowup.Seed
