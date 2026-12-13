import ChaplyginBlowup.AcousticWeakCutoffBound
import ChaplyginBlowup.AcousticFluxRemainderTimeBound

/-! The true ordinary cutoff contribution costs the original
$L^2$ annular tail times the stated inverse radius and time factor. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 2000000 in
/-- The actual weak cutoff pressure error and physical potential-gradient
correction obey the manuscript ordinary source bound on their cutoff annulus. -/
theorem weakCutForcing_ordinary_tail_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {T L : ℝ}, 0 ≤ T → 0 ≤ L →
    ∀ {c G : SpaceTime → ℝ} {v : SpaceTime → Space} (U : Variables ℝ),
      MemLp U.size 2 ((timeMeasure T).prod volume) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space,
        DifferentiableAt ℝ c (t,x) ∧ c (t,x) ≠ 0 ∧ DifferentiableAt ℝ (fun y => v (t,y)) x ∧
        |(c (t,x))⁻¹| ≤ L ∧ ‖v (t,x)‖ ≤ L ∧
        ‖x‖*‖fderiv ℝ (fun y => (c (t,y))⁻¹) x‖ ≤ L ∧
        ‖x‖*‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L) →
      ∀ {R : ℝ}, 0 < R →
      let τ := timeMeasure T
      let χ := outerCutoff R
      let S := {z : SpaceTime | R ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ 2*R}
      let E (z : SpaceTime) := |cutPressureSourceOfWeakGradient χ c U G v z-cutField χ G z|+
        ‖weakPotentialCutGradient χ U v z‖
      ordinaryNorm τ E ≤ ENNReal.ofReal (K*L/R*Real.sqrt T*lpNorm (S.indicator U.size) 2 (τ.prod volume)) := by
  obtain ⟨C,hC,hBound⟩ := weakCutForcing_bound
  refine ⟨3*C,by positivity,?_⟩
  intro T L hT hL c G v U hU hCoeff R hR τ χ S E
  let G' := S.indicator U.size
  have hs : MeasurableSet S := (measurableSet_le measurable_const (continuous_norm.comp continuous_snd).measurable).inter
    (measurableSet_le (continuous_norm.comp continuous_snd).measurable measurable_const)
  have hG : MemLp G' 2 (τ.prod volume) := hU.indicator hs
  have hze : ∀ᵐ z ∂τ.prod volume, ‖E z‖ ≤ (3*C*L/R)*‖G' z‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hCoeff] with z hz
    obtain ⟨hc,hn,hv,hA,hB,hDa,hDv⟩ := hz z.2
    have he := hBound hR hL (G := G) U z.2 hc hn hv hA hB hDa hDv
    have hE : 0 ≤ E z := add_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hE]
    by_cases h : z ∈ S
    · rw [show G' z = U.size z from indicator_of_mem h _,Real.norm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _)]
      obtain ⟨hP,hQ,hR'⟩ := U.components_le_size z
      calc
        _ ≤ (C*L/R)*(|U.p z|+‖U.q z‖+|U.radial z|) := he.1
        _ ≤ (C*L/R)*(3*U.size z) := mul_le_mul_of_nonneg_left (by linarith only [hP,hQ,hR']) (by positivity)
        _ = _ := by ring
    · have hOut : ‖z.2‖ < R ∨ 2*R < ‖z.2‖ := by
        rcases le_or_gt R ‖z.2‖ with hl | hl
        · exact Or.inr (lt_of_not_ge fun hr => h ⟨hl,hr⟩)
        · exact Or.inl hl
      rw [show E z = 0 from he.2 hOut,show G' z = 0 from indicator_of_notMem h _,norm_zero,mul_zero]
  have hRate := ordinaryNorm_le_rate_of_ae (show 0 ≤ 3*C*L/R by positivity) hze
  refine hRate.trans ((mul_le_mul_right (ordinaryNorm_le_sqrtTime_mul_lpNorm hT hG) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*C*L/R)]
  congr 1
  ring

end ChaplyginBlowup.Acoustic
