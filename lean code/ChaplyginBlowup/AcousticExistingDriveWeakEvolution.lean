import ChaplyginBlowup.AcousticDriveSymmetricTrace
import ChaplyginBlowup.AcousticJacobiTraceSum

/-! Recover the physical symmetric weak equation of an already selected
ordinary drive solution, using the original lower-order energy estimate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 18500000 in
theorem AcousticDriveSolution.exists_symmetricWeakEvolution_of_zero_drive_estimate_of_contDiffOne
    {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ 1 (Function.uncurry c) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hVc : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hMin : ∀ t x, c₀ ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {f : SpaceTime → ℝ} {J : SpaceTime → Space}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hJ : MemLp J 2 ((timeMeasure T).prod (volume : Measure Space)))
    (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) f J)
    (hHomogeneousEstimate : ∀ Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0) :
    let S := physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv
    ∃ (W : Trace T EnergySpace) (G : TimeL2 T EnergySpace),
      W (leftEndpoint hT.le) = 0 ∧ S.IsWeakEvolution ⊤ 0 G (traceToLp hT.le W) ∧
      (∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c t x)^2)⁻¹*(W t x).fst,(W t x).snd)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), G t x =
        energyPairMap ((c t x)^2*Y.source.p (t,x),Y.source.q (t,x))) := by
  intro S
  have hρ₀ (t : ℝ) : 0 < (c t 0)⁻¹ := inv_pos.mpr (hc₀.trans_le (hMin t 0))
  have hρ (t : ℝ) : AEMeasurable (fun x => (c t x)⁻¹) (volume : Measure Space) :=
    (((hc t).continuous.measurable).inv).aemeasurable
  have hZero (Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0) :
      Z.energyTrace = 0 := by
    have hNorm : (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t) ≤ ENNReal.ofReal 0 := by
      rw [ENNReal.ofReal_zero]
      exact (le_add_right le_rfl).trans (hHomogeneousEstimate Z)
    exact norm_eq_zero.mp (le_antisymm
      (kineticTrace_norm_le_of_slice_bound Z.state Z.energyTrace (le_refl 0) Z.trace_rep hNorm)
      (norm_nonneg _))
  have hSolve := @exists_acousticDriveSolution_with_symmetricTrace_of_contDiffOne T hT c v hc hv hCc hVc hCm hVm
    c₀ hc₀ hMin C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hSmall f J hf hJ
  obtain ⟨Z,W,F,G,hR,hInitial,hWeak,hFeedback,hW,hG,hSources⟩ := hSolve
  obtain ⟨hW',hG'⟩ := Y.symmetricTrace_congr_of_same_drive hρ₀ hρ hSmall hZero Z W G hW hG
  exact ⟨W,G,hInitial,hWeak,hW',hG'⟩

theorem AcousticDriveSolution.exists_symmetricWeakEvolution_of_zero_drive_estimate
    {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ ∞ (Function.uncurry c) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hVc : ContDiffOn ℝ ∞ (Function.uncurry v) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hMin : ∀ t x, c₀ ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {f : SpaceTime → ℝ} {J : SpaceTime → Space}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hJ : MemLp J 2 ((timeMeasure T).prod (volume : Measure Space)))
    (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) f J)
    (hHomogeneousEstimate : ∀ Z : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) 0 0,
      (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0) :
    let S := physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv
    ∃ (W : Trace T EnergySpace) (G : TimeL2 T EnergySpace),
      W (leftEndpoint hT.le) = 0 ∧ S.IsWeakEvolution ⊤ 0 G (traceToLp hT.le W) ∧
      (∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c t x)^2)⁻¹*(W t x).fst,(W t x).snd)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), G t x =
        energyPairMap ((c t x)^2*Y.source.p (t,x),Y.source.q (t,x))) :=
  AcousticDriveSolution.exists_symmetricWeakEvolution_of_zero_drive_estimate_of_contDiffOne hT c v hc hv
    (hCc.of_le (by simp)) (hVc.of_le (by simp)) hCm hVm hc₀ hMin
    hC hV hKc hKv hLc hLv hLdc hLdv hSmall hf hJ Y hHomogeneousEstimate

end ChaplyginBlowup.Acoustic
