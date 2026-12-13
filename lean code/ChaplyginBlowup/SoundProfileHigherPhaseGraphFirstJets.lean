import ChaplyginBlowup.SoundProfileCompletedPhaseGraphFirstJets

/-! All profiles above the first wave have one inverse frequency left
after an actual first derivative of the physical finite sum. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 9500000 in
theorem ClosedSoundProfilePrefix.higherPhaseGraph_firstJets
    {T w R Peak freq Dφ : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp leading)
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
    let z : SpaceTime := (t,x)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let I := Finset.Icc 2 N
    let V (i : ℕ) (q : SpaceTime × ℝ) := P.mean i q.1+P.oscillation i q
    let H (q : SpaceTime) := ∑ i ∈ I, (freq⁻¹)^i • V i (phaseGraph freq φ q)
    let C := (I.card:ℝ)*Bflow
    DifferentiableAt ℝ φ z → ‖fderiv ℝ φ z‖ ≤ Dφ →
    DifferentiableAt ℝ H z ∧ ‖H z‖ ≤ C*(freq^2)⁻¹ ∧ ‖fderiv ℝ H z‖ ≤ (5*C)*(1+Dφ)*freq⁻¹ := by
  intro z Bword Bflow I V H C hφ hDφ
  let F (i : ℕ) := V i ∘ phaseGraph freq φ
  have hJets (i : ℕ) (hi : i ∈ I) := P.completedPhaseGraph_firstJets hT hf hPeak hAmp t ht x hφ hDφ i
    (Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩)
  have hf₀ := zero_lt_one.trans_le hf
  have hν := inv_nonneg.mpr hf₀.le
  let δ := (freq^2)⁻¹
  have hδ : 0 ≤ δ := inv_nonneg.mpr (sq_nonneg _)
  have hPow (i : ℕ) (hi : i ∈ I) : (freq⁻¹)^i ≤ δ := by
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hf₀) (pow_le_pow_right₀ hf (Finset.mem_Icc.mp hi).1)
  have hNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {B : ℝ} (F : ℕ → E) (hF : ∀ i ∈ I, ‖F i‖ ≤ B) :
      ‖∑ i ∈ I, (freq⁻¹)^i • F i‖ ≤ ((I.card:ℝ)*B)*δ := by
    calc
      _ ≤ ∑ i ∈ I, ‖(freq⁻¹)^i • F i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ I, δ*B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hν _)]
        exact mul_le_mul (hPow i hi) (hF i hi) (norm_nonneg _) hδ
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul] <;> ring
  have hDiff : HasFDerivAt H (∑ i ∈ I, (freq⁻¹)^i • fderiv ℝ (F i) z) z :=
    HasFDerivAt.fun_sum (fun i hi => (hJets i hi).1.hasFDerivAt.const_smul ((freq⁻¹)^i))
  refine ⟨hDiff.differentiableAt,hNorm (fun i => F i z) (fun i hi => (hJets i hi).2.1),?_⟩
  rw [hDiff.fderiv]
  exact (hNorm (fun i => fderiv ℝ (F i) z) (fun i hi => (hJets i hi).2.2)).trans_eq (by
    dsimp only [C,δ]
    field_simp [hf₀.ne'] <;> ring)

end ChaplyginBlowup.Acoustic
