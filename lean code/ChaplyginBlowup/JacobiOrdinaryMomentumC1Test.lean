import ChaplyginBlowup.JacobiOrdinarySolution
import ChaplyginBlowup.SpaceTimeTestApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual Eulerian Jacobi equation can be tested against compact C¹ fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12500000 in
/-- Extend the original weak momentum identity to compact C¹ tests, with the
same physical velocity, pressure gradient, and force. -/
theorem IsOrdinaryJacobiMomentum.test_contDiffOne {T : ℝ} {v G u π : SpaceTime → Space}
    {ρ b : SpaceTime → ℝ} (h : IsOrdinaryJacobiMomentum (T := T) v ρ b G u π)
    {M : ℝ} (hμ : slabMassMeasure T ρ ≤ ENNReal.ofReal M • slabVolume T)
    (hv : MemLp v ∞ (slabMassMeasure T ρ))
    (hγ : MemLp (relativeMassResidual ρ v) ∞ (slabMassMeasure T ρ))
    (hu : MemLp u 2 (slabMassMeasure T ρ))
    (hR : MemLp (fun z => (velocityJacobian v z - b z • 1) (u z) + π z - G z)
      2 (slabMassMeasure T ρ))
    {ψ : SpaceTime → Space} (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ)
    (hO : tsupport ψ ⊆ slabInterior T) :
    (∫ z, ⟪u z, materialDerivative v ψ z + relativeMassResidual ρ v z • ψ z⟫
      ∂slabMassMeasure T ρ) =
    ∫ z, ⟪(velocityJacobian v z - b z • 1) (u z) + π z - G z, ψ z⟫
      ∂slabMassMeasure T ρ := by
  obtain ⟨K,φ,C,hKC,hKO,hψK,hC,hφ,hBound,hVal,hDer⟩ :=
    exists_smoothTest_approximation_one (slabInterior T).isOpen hψ hK hO
  let μ := slabMassMeasure T ρ
  let ν := μ.restrict K
  let γ := relativeMassResidual ρ v
  let R (z : SpaceTime) := (velocityJacobian v z - b z • 1) (u z) + π z - G z
  let W (z : SpaceTime) : SpaceTime := (1,v z)
  let L (f : SpaceTime → Space) (z : SpaceTime) : ℝ :=
    ⟪u z, fderiv ℝ f z (W z) + γ z • f z⟫
  let U (f : SpaceTime → Space) (z : SpaceTime) : ℝ := ⟪R z, f z⟫
  have hν : ν ≤ μ := Measure.restrict_le_self
  have hVol : slabVolume T ≤ (volume : Measure SpaceTime) := Measure.restrict_le_self
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (Measure.le_iff'.1 hμ K).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((Measure.le_iff'.1 hVol K).trans_lt hKC.measure_lt_top))⟩
  obtain ⟨V,hV⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (by simpa only [eLpNorm_exponent_top] using (hv.mono_measure hν).2)
  obtain ⟨Γ,hΓ⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (by simpa only [eLpNorm_exponent_top] using (hγ.mono_measure hν).2)
  have hUV : Integrable u ν := (hu.mono_measure hν).integrable (by norm_num)
  have hRV : Integrable R ν := (hR.mono_measure hν).integrable (by norm_num)
  have hW : AEStronglyMeasurable W ν :=
    aestronglyMeasurable_const.prodMk (hv.mono_measure hν).1
  have hMeasL (f : SpaceTime → Space) (hf : ContDiff ℝ 1 f) :
      AEStronglyMeasurable (L f) ν := by
    have hD := (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := ν)
    have hEval : Continuous (fun p : (SpaceTime →L[ℝ] Space) × SpaceTime => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hUV.aestronglyMeasurable.inner
      ((hEval.comp_aestronglyMeasurable (hD.prodMk hW)).add
        ((hγ.mono_measure hν).1.smul hf.continuous.aestronglyMeasurable))
  have hMeasU (f : SpaceTime → Space) (hf : ContDiff ℝ 1 f) :
      AEStronglyMeasurable (U f) ν := hRV.aestronglyMeasurable.inner hf.continuous.aestronglyMeasurable
  have hLBound (n : ℕ) : ∀ᵐ z ∂ν, ‖L (φ n) z‖ ≤ C*(1+(V:ℝ)+Γ)*‖u z‖ := by
    filter_upwards [hV,hΓ] with z hz hg
    have hvz : ‖v z‖ ≤ (V : ℝ) := hz
    have hγz : ‖γ z‖ ≤ (Γ : ℝ) := hg
    have hwz : ‖W z‖ ≤ 1+(V:ℝ) := by
      change ‖((1:ℝ),v z)‖ ≤ _
      rw [Prod.norm_def,norm_one]
      exact max_le (le_add_of_nonneg_right (show 0 ≤ (V:ℝ) from V.2)) (hvz.trans (le_add_of_nonneg_left zero_le_one))
    have h1 : ‖fderiv ℝ (φ n) z (W z)‖ ≤ C*(1+(V:ℝ)) :=
      ((fderiv ℝ (φ n) z).le_opNorm (W z)).trans
        (mul_le_mul (hBound n z).2 hwz (norm_nonneg _) hC)
    have h2 : ‖γ z • φ n z‖ ≤ C*(Γ:ℝ) := by
      rw [norm_smul,mul_comm C]
      exact mul_le_mul hγz (hBound n z).1 (norm_nonneg _) (by positivity)
    calc
      ‖L (φ n) z‖ ≤ ‖u z‖ * ‖fderiv ℝ (φ n) z (W z) + γ z • φ n z‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖u z‖ * (C*(1+(V:ℝ)) + C*(Γ:ℝ)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
      _ = _ := by ring
  have hUBound (n : ℕ) (z : SpaceTime) : ‖U (φ n) z‖ ≤ C*‖R z‖ :=
    (norm_inner_le_norm _ _).trans (by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hBound n z).1 (norm_nonneg _))
  have hLLim (z : SpaceTime) : Tendsto (fun n => L (φ n) z) atTop (𝓝 (L ψ z)) := by
    have hDz := ((ContinuousLinearMap.apply ℝ Space (W z)).continuous.tendsto _).comp (hDer z)
    exact tendsto_const_nhds.inner (hDz.add (tendsto_const_nhds.smul (hVal z)))
  have hULim (z : SpaceTime) : Tendsto (fun n => U (φ n) z) atTop (𝓝 (U ψ z)) :=
    tendsto_const_nhds.inner (hVal z)
  have hLInt := tendsto_integral_of_dominated_convergence (μ := ν) (fun z => C*(1+(V:ℝ)+Γ)*‖u z‖)
    (fun n => hMeasL (φ n) ((hφ n).1.of_le (by simp)))
    (hUV.norm.const_mul _) hLBound (Eventually.of_forall hLLim)
  have hUInt := tendsto_integral_of_dominated_convergence (μ := ν) (fun z => C*‖R z‖)
    (fun n => hMeasU (φ n) ((hφ n).1.of_le (by simp)))
    (hRV.norm.const_mul _) (fun n => Eventually.of_forall (hUBound n)) (Eventually.of_forall hULim)
  have hSupport (f : SpaceTime → Space) (hf : tsupport f ⊆ K) :
      K.indicator (L f) = L f ∧ K.indicator (U f) = U f := by
    constructor
    · funext z
      by_cases hz : z ∈ K
      · exact indicator_of_mem hz _
      · have hNot : z ∉ tsupport f := fun hz' => hz (hf hz')
        simp [indicator_of_notMem hz,L,fderiv_of_notMem_tsupport ℝ hNot,
          image_eq_zero_of_notMem_tsupport hNot]
    · funext z
      by_cases hz : z ∈ K
      · exact indicator_of_mem hz _
      · have hNot : z ∉ tsupport f := fun hz' => hz (hf hz')
        simp [indicator_of_notMem hz,U,image_eq_zero_of_notMem_tsupport hNot]
  have hRestrict (f : SpaceTime → Space) (hf : tsupport f ⊆ K) :
      (∫ z, L f z ∂ν) = (∫ z, L f z ∂μ) ∧ (∫ z, U f z ∂ν) = ∫ z, U f z ∂μ := by
    obtain ⟨hL,hU⟩ := hSupport f hf
    constructor
    · rw [← integral_indicator hKC.measurableSet,hL]
    · rw [← integral_indicator hKC.measurableSet,hU]
  have hEq (n : ℕ) : (∫ z, L (φ n) z ∂ν) = ∫ z, U (φ n) z ∂ν := by
    let θ : 𝓓(slabInterior T, Space) := ⟨φ n,(hφ n).1,
      hKC.of_isClosed_subset (isClosed_tsupport _) (hφ n).2,(hφ n).2.trans hKO⟩
    obtain ⟨hL,hU⟩ := hRestrict (φ n) (hφ n).2
    rw [hL,hU]
    exact h θ
  change (∫ z, L ψ z ∂μ) = ∫ z, U ψ z ∂μ
  rw [← (hRestrict ψ hψK).1,← (hRestrict ψ hψK).2]
  simp only [hEq] at hLInt
  exact tendsto_nhds_unique hLInt hUInt

end ChaplyginBlowup.Acoustic
