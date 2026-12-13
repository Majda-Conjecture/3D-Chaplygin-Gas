import ChaplyginBlowup.SoundProfileHigherPhaseGraphFirstJets
import ChaplyginBlowup.ActualFirstWaveGraphJets

/-! The first jets of the actual packet perturbation. The leading wave
is purely velocity, so the sound correction starts at inverse frequency
squared. The fast derivative of the leading velocity is kept separately. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 10000000 in
theorem ClosedSoundProfilePrefix.actualPacket_firstOrder
    {T w R Peak freq A Dₐ Dφ F F₁ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
    let z : SpaceTime := (t,x)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let V (i : ℕ) (q : SpaceTime × ℝ) := P.mean i q.1+P.oscillation i q
    let U (q : SpaceTime) := ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ q)
    let u (q : SpaceTime) := (U q).fst
    let s (q : SpaceTime) := (U q).snd
    DifferentiableAt ℝ a z → DifferentiableAt ℝ φ z → DifferentiableAt ℝ f (freq*φ z) →
    ‖a z‖ ≤ A → ‖fderiv ℝ a z‖ ≤ Dₐ → ‖fderiv ℝ φ z‖ ≤ Dφ →
    |f (freq*φ z)| ≤ F → |deriv f (freq*φ z)| ≤ F₁ →
    DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ s z ∧
      ‖u z‖ ≤ F*A*freq⁻¹+C*(freq^2)⁻¹ ∧ |s z| ≤ C*(freq^2)⁻¹ ∧
      ‖fderiv ℝ u z‖ ≤ F*Dₐ*freq⁻¹+F₁*A*Dφ+(5*C)*(1+Dφ)*freq⁻¹ ∧
      ‖fderiv ℝ s z‖ ≤ (5*C)*(1+Dφ)*freq⁻¹ := by
  intro z Bword Bflow C V U u s ha hφ hFdiff hA hDₐ hDφ hF hF₁
  let H (q : SpaceTime) := ∑ i ∈ Finset.Icc 2 N, (freq⁻¹)^i • V i (phaseGraph freq φ q)
  let W (q : SpaceTime) := freq⁻¹ • (f (freq*φ q) • a q)
  let H₁ : SpaceTime → Space := (fst ℝ Space ℝ) ∘ H
  let H₂ : SpaceTime → ℝ := (snd ℝ Space ℝ) ∘ H
  have hSet : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hU : U = fun q => (W q,0)+H q := by
    funext q
    dsimp only [U,H]
    rw [hSet,Finset.sum_insert (by simp [Finset.mem_Icc])]
    change ((freq⁻¹)^1 • (P.mean 1 q+P.oscillation 1 (phaseGraph freq φ q)))+H q = _
    rw [P.mean_first_zero,P.first_eq]
    simp only [Pi.zero_apply,zero_add,pow_one,phaseGraph,W,Prod.smul_mk,smul_zero] <;> rfl
  have hu : u = W+H₁ := by
    funext q
    simp only [u,hU,Prod.fst_add,Pi.add_apply,H₁,Function.comp_apply] <;> rfl
  have hs : s = H₂ := by
    funext q
    simp only [s,hU,Prod.snd_add,zero_add,H₂,Function.comp_apply] <;> rfl
  have hf₀ := zero_lt_one.trans_le hf
  obtain ⟨hW₀,hW₁⟩ := firstWaveGraph_value_and_derivative hf₀ z ha hφ hFdiff hA hDₐ hDφ hF hF₁
  have hWd : DifferentiableAt ℝ W z := by
    have hp : DifferentiableAt ℝ (fun q => freq*φ q) z := (differentiableAt_const freq).mul hφ
    exact ((hFdiff.comp z hp).smul ha).const_smul freq⁻¹
  obtain ⟨hH,hH₀,hHD⟩ := P.higherPhaseGraph_firstJets hT hf hPeak hAmp t ht x hφ hDφ
  have hH₁ : DifferentiableAt ℝ H₁ z := (fst ℝ Space ℝ).differentiableAt.comp z hH
  have hH₂ : DifferentiableAt ℝ H₂ z := (snd ℝ Space ℝ).differentiableAt.comp z hH
  have hD₁ : ‖fderiv ℝ H₁ z‖ ≤ (5*C)*(1+Dφ)*freq⁻¹ := by
    rw [show fderiv ℝ H₁ z = (fst ℝ Space ℝ).comp (fderiv ℝ H z) from
      ((fst ℝ Space ℝ).hasFDerivAt.comp z hH.hasFDerivAt).fderiv]
    exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans hHD
  have hD₂ : ‖fderiv ℝ H₂ z‖ ≤ (5*C)*(1+Dφ)*freq⁻¹ := by
    rw [show fderiv ℝ H₂ z = (snd ℝ Space ℝ).comp (fderiv ℝ H z) from
      ((snd ℝ Space ℝ).hasFDerivAt.comp z hH.hasFDerivAt).fderiv]
    exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))).trans hHD
  rw [hu,hs]
  refine ⟨hWd.add hH₁,hH₂,?_,?_,?_,hD₂⟩
  · exact (norm_add_le _ _).trans (add_le_add hW₀ ((norm_fst_le (H z)).trans hH₀))
  · rw [← Real.norm_eq_abs]
    exact (norm_snd_le (H z)).trans hH₀
  · rw [fderiv_add hWd hH₁]
    exact (norm_add_le _ _).trans (add_le_add hW₁ hD₁)

end ChaplyginBlowup.Acoustic
