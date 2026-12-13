import ChaplyginBlowup.JacobiCorrectedMaterialEquation
import ChaplyginBlowup.SpaceTimeTestApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The material equation of the same velocity can be tested against
compactly supported first-order tests. This permits the actual
coordinate pullback at finite time regularity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace Distributions Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 15000000 in
theorem materialAdjoint_test_contDiffOne
    {T : ℝ} {m : Measure SpaceTime} {v z d : SpaceTime → Space} {γ : SpaceTime → ℝ}
    (hz₂ : MemLp z 2 m) (hd₂ : MemLp d 2 m)
    (h : ∀ ψ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪z y,materialDerivative v (ψ : SpaceTime → Space) y+γ y • ψ y⟫ ∂m) =
        -∫ y, ⟪d y,ψ y⟫ ∂m)
    (hv : ContinuousOn v (slabInterior T))
    (hγ : ContinuousOn γ (slabInterior T))
    (hLoc : ∀ K : Set SpaceTime, IsCompact K → m K < ⊤)
    {φ : SpaceTime → Space} (hφ : ContDiff ℝ 1 φ) (hKφ : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ slabInterior T) :
    (∫ y, ⟪z y,materialDerivative v φ y+γ y • φ y⟫ ∂m) = -∫ y, ⟪d y,φ y⟫ ∂m := by
  let O := slabInterior T
  obtain ⟨K,ψ,C,hK,hKO,hφK,hC,hψ,hBound,hVal,hDer⟩ :=
    exists_smoothTest_approximation_one O.isOpen hφ hKφ hφO
  let μ := m.restrict K
  letI : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hLoc K hK⟩
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (hv.mono hKO)
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn (hγ.mono hKO)
  let V := 1+max a 0
  let B := max b 0
  have hV (y : SpaceTime) (hy : y ∈ K) : ‖((1:ℝ),v y)‖ ≤ V := by
    change max ‖(1:ℝ)‖ ‖v y‖ ≤ V
    exact max_le (by simp [V]) ((ha y hy).trans ((le_max_left _ _).trans (by dsimp only [V]; linarith)))
  have hB (y : SpaceTime) (hy : y ∈ K) : ‖γ y‖ ≤ B := (hb y hy).trans (le_max_left _ _)
  let A (p : SpaceTime → Space) (y : SpaceTime) :=
    ⟪z y,materialDerivative v p y+γ y • p y⟫
  let F (p : SpaceTime → Space) (y : SpaceTime) := ⟪d y,p y⟫
  let MA (y : SpaceTime) := (C*V+B*C)*‖z y‖
  let MF (y : SpaceTime) := C*‖d y‖
  have hz : Integrable (z : SpaceTime → Space) μ :=
    (hz₂.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hd : Integrable (d : SpaceTime → Space) μ :=
    (hd₂.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hIA : Integrable MA μ := hz.norm.const_mul _
  have hIF : Integrable MF μ := hd.norm.const_mul _
  have hMeas (p : SpaceTime → Space) (hp : ContDiff ℝ 1 p) :
      AEStronglyMeasurable (A p) μ ∧ AEStronglyMeasurable (F p) μ := by
    let E (q : (SpaceTime →L[ℝ] Space) × SpaceTime) := q.1 q.2
    have hE : Continuous E := continuous_fst.clm_apply continuous_snd
    have hVm : AEStronglyMeasurable (fun y => ((1:ℝ),v y)) μ :=
      aestronglyMeasurable_const.prodMk ((hv.mono hKO).aestronglyMeasurable hK.measurableSet)
    have hGm : AEStronglyMeasurable γ μ := (hγ.mono hKO).aestronglyMeasurable hK.measurableSet
    have hD := (hp.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := μ)
    have hA : AEStronglyMeasurable (materialDerivative v p) μ :=
      hE.comp_aestronglyMeasurable (hD.prodMk hVm)
    exact ⟨hz.aestronglyMeasurable.inner (hA.add (hGm.smul hp.continuous.aestronglyMeasurable)),
      hd.aestronglyMeasurable.inner hp.continuous.aestronglyMeasurable⟩
  have hEst (n : ℕ) : ∀ᵐ y ∂μ, ‖A (ψ n) y‖ ≤ MA y ∧ ‖F (ψ n) y‖ ≤ MF y := by
    filter_upwards [ae_restrict_mem (μ := m) hK.measurableSet] with y hy
    have hG := hBound n y
    have hMul : ‖materialDerivative v (ψ n) y‖ ≤ C*V :=
      ((fderiv ℝ (ψ n) y).le_opNorm (1,v y)).trans
        (mul_le_mul hG.2 (hV y hy) (norm_nonneg _) hC)
    have hRes : ‖γ y • ψ n y‖ ≤ B*C := by
      rw [norm_smul]
      exact mul_le_mul (hB y hy) hG.1 (norm_nonneg _) (le_max_right _ _)
    exact ⟨(norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hMul hRes)) (norm_nonneg _)).trans_eq
        (mul_comm _ _)),(norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      ((mul_le_mul_of_nonneg_left hG.1 (norm_nonneg _)).trans_eq (mul_comm _ _))⟩
  have hPA (y : SpaceTime) : Tendsto (fun n => A (ψ n) y) atTop (𝓝 (A φ y)) := by
    have hE := ((ContinuousLinearMap.apply ℝ Space (1,v y)).continuous.tendsto _).comp (hDer y)
    exact tendsto_const_nhds.inner (hE.add (tendsto_const_nhds.smul (hVal y)))
  have hPF (y : SpaceTime) : Tendsto (fun n => F (ψ n) y) atTop (𝓝 (F φ y)) :=
    tendsto_const_nhds.inner (hVal y)
  have hLA := tendsto_integral_of_dominated_convergence (μ := μ) MA
    (fun n => (hMeas (ψ n) ((hψ n).1.of_le (by simp))).1) hIA
    (fun n => (hEst n).mono fun _ hy => hy.1) (Eventually.of_forall hPA)
  have hLF := tendsto_integral_of_dominated_convergence (μ := μ) MF
    (fun n => (hMeas (ψ n) ((hψ n).1.of_le (by simp))).2) hIF
    (fun n => (hEst n).mono fun _ hy => hy.2) (Eventually.of_forall hPF)
  have hI (p : SpaceTime → Space) (hp : tsupport p ⊆ K) :
      (∫ y, A p y ∂μ) = ∫ y, A p y ∂m := by
    rw [← integral_indicator hK.measurableSet]
    refine congrArg (fun f : SpaceTime → ℝ => ∫ y, f y ∂m) ?_
    funext y
    by_cases hy : y ∈ K
    · exact indicator_of_mem hy _
    · have hOut : y ∉ tsupport p := fun h => hy (hp h)
      simp only [indicator_of_notMem hy,A,materialDerivative,fderiv_of_notMem_tsupport ℝ hOut,
        zero_apply,image_eq_zero_of_notMem_tsupport hOut,smul_zero,add_zero,inner_zero_right]
  have hJ (p : SpaceTime → Space) (hp : tsupport p ⊆ K) :
      (∫ y, F p y ∂μ) = ∫ y, F p y ∂m := by
    rw [← integral_indicator hK.measurableSet]
    refine congrArg (fun f : SpaceTime → ℝ => ∫ y, f y ∂m) ?_
    funext y
    by_cases hy : y ∈ K
    · exact indicator_of_mem hy _
    · have hOut : y ∉ tsupport p := fun h => hy (hp h)
      simp only [indicator_of_notMem hy,F,image_eq_zero_of_notMem_tsupport hOut,inner_zero_right]
  have hE (n : ℕ) : (∫ y, A (ψ n) y ∂μ) = -∫ y, F (ψ n) y ∂μ := by
    rw [hI _ (hψ n).2,hJ _ (hψ n).2]
    let g : 𝓓(O,Space) := ⟨ψ n,(hψ n).1,
      hK.of_isClosed_subset (isClosed_tsupport _) (hψ n).2,(hψ n).2.trans hKO⟩
    exact h g
  have hEqual := tendsto_nhds_unique hLA (hLF.neg.congr (fun n => (hE n).symm))
  rw [hI _ hφK,hJ _ hφK] at hEqual
  exact hEqual

theorem IsWeakMassMaterialDerivative.test_contDiffOne
    {T : ℝ} {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} {z d : MassSlabL2 T ρ}
    (h : IsWeakMassMaterialDerivative ρ v z d)
    (hv : ContinuousOn v (slabInterior T))
    (hγ : ContinuousOn (relativeMassResidual ρ v) (slabInterior T))
    (hLoc : ∀ K : Set SpaceTime, IsCompact K → slabMassMeasure T ρ K < ⊤)
    {φ : SpaceTime → Space} (hφ : ContDiff ℝ 1 φ) (hKφ : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ slabInterior T) :
    (∫ y, ⟪z y,materialDerivative v φ y+relativeMassResidual ρ v y • φ y⟫ ∂slabMassMeasure T ρ) =
      -∫ y, ⟪d y,φ y⟫ ∂slabMassMeasure T ρ := by
  exact materialAdjoint_test_contDiffOne (Lp.memLp z) (Lp.memLp d) h hv hγ hLoc hφ hKφ hφO

end ChaplyginBlowup.Acoustic
