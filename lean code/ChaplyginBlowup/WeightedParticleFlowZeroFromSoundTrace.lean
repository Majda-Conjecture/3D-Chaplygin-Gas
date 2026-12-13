import ChaplyginBlowup.ClosedFlowZeroDisplacementBound
import ChaplyginBlowup.WeightedParticleFlowFromSoundTrace

/-! The seed estimate in the physical flow class keeps the velocity
component of the same closed sound state. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 13000000 in
theorem completeFlow_zeroDisplacement_weightedBound_of_soundTrace {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (hStart : ∀ x, X (0,x) = x) (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {K : ℝ} (hK : 1 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    {a R L Mvel : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hL : 0 ≤ L) (hMvel : 0 ≤ Mvel)
    (hSpeed : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ Mvel)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L)
    (c : SpaceTime → ℝ) (U : Trace T EnergySpace)
    (hRep : ∀ t, (U t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let C := (1+Mvel*T/R)^(2*a)*(6*K^6)
    ∀ s t : Icc (0:ℝ) T,
      let D := fun x => X (t,V s x)-x
      MemLp D 2 μ ∧ lpNorm D 2 μ ≤ |(t:ℝ)-(s:ℝ)| * (C^(1/2:ℝ)*‖U‖) := by
  intro μ C
  let χ := conjugatingWeight a R
  let Lᵥ := WithLp.sndL 2 ℝ ℝ Space
  let Aᵥ : EnergySpace →L[ℝ] HilbertSpatialL2 Space := Lᵥ.compLpL (μ := volume) 2
  have hLᵥ : ‖Lᵥ‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) w
  have hAᵥ : ‖Aᵥ‖ ≤ 1 := Lᵥ.norm_compLpL_le.trans hLᵥ
  have hVel (t : Icc (0:ℝ) T) : MemLp (fun x => v (t,x)) 2 μ ∧
      lpNorm (fun x => v (t,x)) 2 μ ≤ ‖U‖ := by
    have hEq : (Aᵥ (U t) : Space → Space) =ᵐ[volume] fun x => χ x • v (t,x) := by
      filter_upwards [Lᵥ.coeFn_compLpL (U t),hRep t] with x hx hUx
      rw [show Aᵥ (U t) x = Lᵥ (U t x) from hx,hUx,Lᵥ.map_smul]
      rfl
    have hχv := (memLp_congr_ae hEq).mp (Lp.memLp (Aᵥ (U t)))
    have hvc : Continuous (fun x => v (t,x)) := hv.continuous.comp (continuous_const.prodMk continuous_id)
    have hRead := eLpNorm_density_sq (w := χ) (conjugatingWeight_contDiff a R).continuous
      (fun x => (conjugatingWeight_pos a R x).le) hvc
    have hMem : MemLp (fun x => v (t,x)) 2 μ :=
      ⟨hvc.aestronglyMeasurable,hRead.trans_lt hχv.eLpNorm_lt_top⟩
    refine ⟨hMem,?_⟩
    rw [← toReal_eLpNorm (p := 2) hMem.1,hRead,← eLpNorm_congr_ae hEq,← Lp.norm_def]
    calc
      _ ≤ ‖Aᵥ‖*‖U t‖ := Aᵥ.le_opNorm _
      _ ≤ 1*‖U t‖ := mul_le_mul_of_nonneg_right hAᵥ (norm_nonneg _)
      _ ≤ ‖U‖ := by rw [one_mul]; exact U.norm_coe_le_norm t
  have hvData := Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ _)
  obtain ⟨A,P,hP,hAX,hPX,hEq⟩ := exists_particle_paths_of_closed_flow hT.le hL
    (fun t ht => hFlow.path_rate ⟨t,ht⟩) hStart hvData.1 hvData.2.2.2.1 hLow
  exact completeFlow_zeroDisplacement_weightedBound_of_closedPath hT hFlow A hP hAX hPX hEq
    hK hF hG V hV hXV hVX ha hR hMvel (norm_nonneg _) hSpeed hVel

end ChaplyginBlowup.Acoustic
