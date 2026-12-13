import ChaplyginBlowup.AcousticContinuousPotential
import ChaplyginBlowup.TimePrimitiveGraph
import Mathlib.MeasureTheory.Function.Holder

/-! Spatially restricted potentials have the true Bochner H¹ time graph,
as follows from the already identified scalar time primitive. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem intervalIntegral_precompose {T : ℝ} {E D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (t : Icc (0:ℝ) T) (L : E →L[ℝ] D) {g : ℝ → E}
    (hg : Integrable g (timeMeasure T)) :
    L (∫ s in 0..(t : ℝ), g s) = ∫ s in 0..(t : ℝ), L (g s) := by
  rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
  exact (L.integral_comp_comm (hg.mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl))).symm

set_option maxHeartbeats 5900000 in
theorem localized_potential_H1_of_primitive {T : ℝ} (hT : 0 < T)
    (ψ : Trace T Potential) (A : TimeL2 T ScalarL2) {B : ℝ → Potential}
    (hB : MemLp B 2 (timeMeasure T))
    (hψ : ∀ t : Icc (0:ℝ) T,
      ((ψ t-ψ (leftEndpoint hT.le) : Potential) : Space → ℝ) =ᵐ[volume]
        fun x => (∫ s in 0..(t : ℝ), A s) x + (∫ s in 0..(t : ℝ), B s) x)
    {χ : Space → ℝ} (hχ₃ : MemLp χ 3 (volume : Measure Space)) (hχtop : MemLp χ ⊤ (volume : Measure Space)) :
    ∃ w : H1 (E := ScalarL2) T,
      (∀ᵐ t ∂timeMeasure T, ((w : Graph T ScalarL2).fst t : Space → ℝ) =ᵐ[volume]
        fun x => χ x * traceExtension hT.le ψ t x) ∧
      (∀ᵐ t ∂timeMeasure T, ((w : Graph T ScalarL2).snd t : Space → ℝ) =ᵐ[volume]
        fun x => χ x * (A t x+B t x)) := by
  let μ := timeMeasure T
  let t₀ := leftEndpoint hT.le
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
  let _ : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  let _ : ENNReal.HolderTriple 3 6 2 := ⟨by
    have h₃ : (3:ℝ≥0) ≠ 0 := by norm_num
    have h₆ : (6:ℝ≥0) ≠ 0 := by norm_num
    have h₂ : (2:ℝ≥0) ≠ 0 := by norm_num
    have h : (3:ℝ≥0)⁻¹+6⁻¹=2⁻¹ := by
      apply NNReal.eq
      push_cast <;> norm_num
    simpa only [ENNReal.coe_add,ENNReal.coe_inv h₃,ENNReal.coe_inv h₆,ENNReal.coe_inv h₂,
      ENNReal.coe_ofNat] using congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) h⟩
  let L : Potential →L[ℝ] ScalarL2 :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure Space) 3 6 2 (hχ₃.toLp χ)
  let M : ScalarL2 →L[ℝ] ScalarL2 :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure Space) ⊤ 2 2 (hχtop.toLp χ)
  have hL (g : Potential) : (L g : Space → ℝ) =ᵐ[volume] fun x => χ x*g x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hχ₃.toLp χ) g,hχ₃.coeFn_toLp]
      with x h₁ h₂
    change L g x = (hχ₃.toLp χ) x*g x at h₁
    exact h₁.trans (congrArg (·*g x) h₂)
  have hM (g : ScalarL2) : (M g : Space → ℝ) =ᵐ[volume] fun x => χ x*g x := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hχtop.toLp χ) g,hχtop.coeFn_toLp]
      with x h₁ h₂
    change M g x = (hχtop.toLp χ) x*g x at h₁
    exact h₁.trans (congrArg (·*g x) h₂)
  let B' := hB.toLp B
  let F := M.compLpL 2 μ A + L.compLpL 2 μ B'
  have hF : ∀ᵐ t ∂μ, F t = M (A t)+L (B t) := by
    filter_upwards [Lp.coeFn_add (M.compLpL 2 μ A) (L.compLpL 2 μ B'),
        M.coeFn_compLpL (μ := μ) A,L.coeFn_compLpL (μ := μ) B',hB.coeFn_toLp]
      with t h₁ h₂ h₃ h₄
    change F t = _ at h₁
    rw [h₁,Pi.add_apply,h₂,h₃,show B' t = B t from h₄]
  let v₀ := L (ψ t₀)
  let v : Trace T ScalarL2 := ⟨fun t => L (ψ t),L.continuous.comp ψ.continuous⟩
  let c : smoothPaths ScalarL2 := ⟨fun _ => v₀,by
    change ContDiff ℝ ∞ (fun _ : ℝ => v₀)
    exact contDiff_const⟩
  have hv (t : Icc (0:ℝ) T) : v t = v₀+primitiveTrace hT.le F t := by
    let a := ∫ s in 0..(t : ℝ), A s
    let b := ∫ s in 0..(t : ℝ), B s
    have hEq : L (ψ t-ψ t₀) = M a+L b := by
      apply Lp.ext
      filter_upwards [hL (ψ t-ψ t₀),hψ t,Lp.coeFn_add (M a) (L b),hM a,hL b]
        with x h₁ h₂ h₃ h₄ h₅
      change (ψ t-ψ t₀) x = a x+b x at h₂
      rw [h₁,h₂,h₃,Pi.add_apply,h₄,h₅,mul_add]
    have hAm := (Lp.memLp A).integrable (by norm_num)
    have hBm := hB.integrable (by norm_num)
    have hν : (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ)) ≤ μ :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl
    have hInt : primitiveTrace hT.le F t = M a+L b := by
      rw [primitiveTrace_apply,show M a = _ from intervalIntegral_precompose t M hAm,
        show L b = _ from intervalIntegral_precompose t L hBm,
        ← intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).2 ((M.integrable_comp hAm).mono_measure hν))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).2 ((L.integrable_comp hBm).mono_measure hν))]
      simp only [intervalIntegral.integral_of_le t.property.1]
      exact integral_congr_ae (ae_mono hν hF)
    change L (ψ t) = L (ψ t₀)+primitiveTrace hT.le F t
    rw [hInt,← hEq,map_sub]
    abel
  let W : Graph T ScalarL2 := smoothGraph T c + primitiveGraph hT.le F
  have hW : W ∈ H1 (E := ScalarL2) T :=
    (H1 T).add_mem ((smoothInH1 T c).property) (primitiveGraph_mem_H1 hT F)
  refine ⟨⟨W,hW⟩,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      Lp.coeFn_add (smoothGraph T c).fst (traceToLp hT.le (primitiveTrace hT.le F)),
      smoothGraph_fst_ae T c,traceToLp_ae hT.le (primitiveTrace hT.le F)]
      with t ht h₀ h₁ h₂
    let t' : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
    have hh := hv t'
    change L (ψ t') = v₀+primitiveTrace hT.le F t' at hh
    change W.fst t = _ at h₀
    change (smoothGraph T c).fst t = v₀ at h₁
    rw [h₀,Pi.add_apply,h₁,h₂,traceExtension,projIcc_of_mem _ t'.property,← hh]
    have he : projIcc 0 T hT.le t = t' := projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)
    simp only [traceExtension,he]
    exact hL (ψ t')
  · have hD : (smoothGraph T c).snd = 0 := by
      apply Lp.ext
      filter_upwards [smoothGraph_snd_ae T c,Lp.coeFn_zero ScalarL2 2 μ]
        with t h₀ h₁
      change (smoothGraph T c).snd t = deriv (fun _ : ℝ => v₀) t at h₀
      simp only [h₀,h₁,Pi.zero_apply,deriv_const]
    have hW' : W.snd = F := by
      change (smoothGraph T c).snd+F = F
      rw [hD,zero_add]
    filter_upwards [hF] with t ht
    change (W.snd t : Space → ℝ) =ᵐ[volume] _
    rw [hW',ht]
    filter_upwards [Lp.coeFn_add (M (A t)) (L (B t)),hM (A t),hL (B t)] with x h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,mul_add]

end ChaplyginBlowup.Acoustic
