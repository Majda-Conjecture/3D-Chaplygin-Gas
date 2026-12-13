import ChaplyginBlowup.SeedEnthalpyCurvatureFromPhysicalError
import ChaplyginBlowup.SeedNewtonPhysicalSoundTensors
import ChaplyginBlowup.FirstPacketCorrectedHessianMachBudget

/-! Propagate the Hessian and the one-sided Jacobi allowance to the
same exact correction. All derivatives here are spatial derivatives of
the actual closed-time slices, including at the initial and final faces. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

theorem ClosedSeedNewtonSolution.enthalpy_hessian_of_actual_sound_error
    {T aw R err Kerr : ℝ} {q : ℕ} {U : SpaceTime → SoundState}
    (seed : ClosedSeedNewtonSolution U T aw R err q) (hq : 2 ≤ q)
    (haw : 0 ≤ aw) (hK : 0 ≤ Kerr) (hErr : 0 ≤ err) (hErr₁ : err ≤ 1)
    (smooth : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T) (x : Space) :
    let c (y : Space) := (U (t,y)).snd
    let exactSound (y : Space) := (seed.flow.ρ t y)⁻¹
    let H (f : Space → ℝ) := fderiv ℝ (gradient (fun y => (1-(f y)^2)/2)) x
    let loss := (16*Kerr+18)*err
    |c x| ≤ Kerr → ‖gradient c x‖ ≤ Kerr → ‖fderiv ℝ (gradient c) x‖ ≤ Kerr →
    ‖H exactSound-H c‖ ≤ loss ∧
      ∀ e : Space, ⟪H exactSound e,e⟫_ℝ ≤ ⟪H c e,e⟫_ℝ+loss*‖e‖^2 := by
  intro c exactSound H loss h₀ h₁ h₂
  obtain ⟨sd,tensors⟩ := seed.physical_sound_error_tensors haw smooth t
  let d (y : Space) := exactSound y-c y
  change ContDiff ℝ ∞ d at sd
  change ∀ n ≤ q, ∀ y, ‖iteratedFDeriv ℝ n d y‖ ≤ (3:ℝ)^n*err at tensors
  have sc : ContDiff ℝ ∞ c := contDiffOn_univ.mp (smooth.snd.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have d₀ : |d x| ≤ err := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,one_mul] using tensors 0 (by omega) x
  have d₁ : ‖gradient d x‖ ≤ 3*err := by
    rw [gradient,LinearIsometryEquiv.norm_map,← norm_iteratedFDeriv_one]
    simpa only [pow_one] using tensors 1 (by omega) x
  have d₂ : ‖fderiv ℝ (gradient d) x‖ ≤ 9*err := by
    let L := (toDual ℝ Space).symm
    have hs := (sd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have hd : fderiv ℝ (gradient d) x = L.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ d) x) :=
      (L.toContinuousLinearMap.hasFDerivAt.comp x hs.hasFDerivAt).fderiv
    have hNorm : ‖fderiv ℝ (gradient d) x‖ ≤ ‖iteratedFDeriv ℝ 2 d x‖ := by
      rw [hd,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
      change ‖L (fderiv ℝ (fderiv ℝ d) x y)‖ ≤ _
      rw [L.norm_map]
      exact (fderiv ℝ (fderiv ℝ d) x).le_opNorm y
    exact hNorm.trans (by simpa only [show (3:ℝ)^2 = 9 by norm_num] using tensors 2 hq x)
  have hSum : c+d = exactSound := by
    funext y
    simp only [d,Pi.add_apply]
    ring
  simpa only [H,loss,hSum] using
    enthalpy_hessian_after_sound_error sc sd x hK hErr hErr₁ h₀ h₁ h₂ d₀ d₁ d₂

theorem ClosedSeedNewtonSolution.first_packet_hessian_after_correction
    {T aw R err Kerr μ Y freq Abs Signed : ℝ} {q : ℕ} {U : SpaceTime → SoundState}
    (seed : ClosedSeedNewtonSolution U T aw R err q) (hq : 2 ≤ q)
    (haw : 0 ≤ aw) (hK : 0 ≤ Kerr) (hErr : 0 ≤ err) (hErr₁ : err ≤ 1)
    (hμ : 0 < μ) (hY : 2 ≤ Y) (hFreq : Y^4 = freq)
    (hMach : μ⁻¹ ≤ Y) (hKY : Kerr ≤ Y) (hAccuracy : 6*err ≤ Y/freq^2) (hTY : T ≤ Y)
    (smooth : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space))) :
    (∀ (t : Icc (0:ℝ) T) x,
      let c (y : Space) := (U (t,y)).snd
      let H := fderiv ℝ (gradient (fun y => (1-(c y)^2)/2)) x
      |c x| ≤ Kerr ∧ ‖gradient c x‖ ≤ Kerr ∧ ‖fderiv ℝ (gradient c) x‖ ≤ Kerr ∧
      ‖H‖ ≤ Abs ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ Signed*‖e‖^2) →
    let loss := (16*Kerr+18)*err
    loss*T^2/Real.pi^2 ≤ Y⁻¹ ∧
    ∀ (t : Icc (0:ℝ) T) x,
      let H := fderiv ℝ (gradient (fun y => (1-((seed.flow.ρ t y)⁻¹)^2)/2)) x
      ‖H‖ ≤ Abs+μ^2 ∧ ∀ e : Space, ⟪H e,e⟫_ℝ ≤ (Signed+loss)*‖e‖^2 := by
  intro candidate loss
  obtain ⟨hSize,hClock⟩ := first_packet_newton_hessian_error_at_mach hμ hY hFreq hMach hK hKY hErr
    hAccuracy seed.solves.positiveTime.le hTY
  refine ⟨hClock,?_⟩
  intro t x H
  obtain ⟨h₀,h₁,h₂,absolute,oneSided⟩ := candidate t x
  obtain ⟨hDelta,hSign⟩ := seed.enthalpy_hessian_of_actual_sound_error hq haw hK hErr hErr₁ smooth t x h₀ h₁ h₂
  let Hₐ := fderiv ℝ (gradient (fun y => (1-((U (t,y)).snd)^2)/2)) x
  have hSplit : H = H-Hₐ+Hₐ := (sub_add_cancel H Hₐ).symm
  refine ⟨?_,?_⟩
  · calc
      ‖H‖ = ‖H-Hₐ+Hₐ‖ := congrArg norm hSplit
      _ ≤ ‖H-Hₐ‖+‖Hₐ‖ := norm_add_le _ _
      _ ≤ μ^2+Abs := add_le_add (hDelta.trans hSize) absolute
      _ = Abs+μ^2 := add_comm _ _
  · intro e
    exact (hSign e).trans ((add_le_add (oneSided e) le_rfl).trans_eq (by ring))

end ChaplyginBlowup.Seed
