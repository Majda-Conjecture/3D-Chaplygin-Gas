import ChaplyginBlowup.SoundProfilePreparedStateMargin

/-! The closed finite field is one inverse frequency from its parent.
Its sound component starts at the second inverse frequency. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 10500000 in
theorem ClosedSoundProfilePrefix.closedPhaseGraph_stateDistances
    {T w R Peak freq : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let V (i : ℕ) (q : SpaceTime × ℝ) := P.mean i q.1+P.oscillation i q
    let U (q : SpaceTime) := (v q,c q)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ q)
    ∀ z ∈ S, ‖U z-(v z,c z)‖ ≤ (N:ℝ)*Bflow*freq⁻¹ ∧
      |(U z).snd-c z| ≤ (((Finset.Icc 2 N).card:ℝ)*Bflow)*(freq^2)⁻¹ := by
  intro I S Bword Bflow V U z hz
  let t : I := ⟨z.1,hz.1⟩
  have hBounds := P.preparedLevelReadouts hT hPeak hAmp
  have hVal (i : ℕ) (hi : i ∈ Finset.Icc 1 N) (s : I) (y : Space × ℝ) : ‖V i ((s,y.1),y.2)‖ ≤ Bflow := by
    exact (by simpa only [Ray.profileSlabTimeSlice,iteratedDerivWithin_zero,cylinderProfile] using
      (hBounds.2.2.2 i hi s y).1)
  refine ⟨preparedPacket_phaseGraph_stateDistance hf (fun q => (v q,c q)) φ V hVal t z.2,?_⟩
  let H : SoundState := ∑ i ∈ Finset.Icc 2 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
  have hSet : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hZero : (V 1 (phaseGraph freq φ z)).snd = 0 := by
    simp only [V,phaseGraph,P.mean_first_zero,Pi.zero_apply,zero_add,P.first_eq]
  have hOne : (((freq⁻¹)^1) • V 1 (phaseGraph freq φ z)).snd = 0 := by
    change ((freq⁻¹)^1) • (V 1 (phaseGraph freq φ z)).snd = 0
    rw [hZero,smul_zero]
  have hSound : (U z).snd-c z = H.snd := by
    dsimp only [U,H]
    rw [hSet,sum_insert (by simp [Finset.mem_Icc])]
    simp only [Prod.snd_add,hOne,zero_add,add_sub_cancel_left]
  have hf₀ := zero_lt_one.trans_le hf
  have hTerm (i : ℕ) (hi : i ∈ Finset.Icc 2 N) : ‖(freq⁻¹)^i • V i (phaseGraph freq φ z)‖ ≤ Bflow*(freq^2)⁻¹ := by
    have hIncl : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩
    have hPow : (freq⁻¹)^i ≤ (freq^2)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hf₀) (pow_le_pow_right₀ hf (Finset.mem_Icc.mp hi).1)
    have hPoint : ‖V i (phaseGraph freq φ z)‖ ≤ Bflow := hVal i hIncl t (z.2,freq*φ z)
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hf₀.le) _)]
    exact (mul_le_mul hPow hPoint (norm_nonneg _) (inv_nonneg.mpr (sq_nonneg _))).trans_eq (mul_comm _ _)
  rw [hSound,← Real.norm_eq_abs]
  calc
    _ ≤ ‖H‖ := norm_snd_le H
    _ ≤ ∑ i ∈ Finset.Icc 2 N, ‖(freq⁻¹)^i • V i (phaseGraph freq φ z)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.Icc 2 N, Bflow*(freq^2)⁻¹ := sum_le_sum hTerm
    _ = _ := by simp only [sum_const,nsmul_eq_mul] <;> ring

end ChaplyginBlowup.Acoustic
