import ChaplyginBlowup.PreparedPacketHistoryPhaseSlice

/-! Sum the physical history slices of the actual finite state. The
oscillation prices the fast phase, and the mean starts at inverse square. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private theorem lpNorm_historyProfileSum_iteratedFDeriv {freq : ℝ} (hf : 1 ≤ freq)
    (m j : ℕ) (s : Finset ℕ) (hIndex : ∀ i ∈ s, j ≤ i)
    (u : ℕ → Space → AcousticFibre) (B : ℕ → ℝ)
    (hU : ∀ i ∈ s, ContDiff ℝ ∞ (u i))
    (hLp : ∀ i ∈ s, MemLp (iteratedFDeriv ℝ m (u i)) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ m (u i)) 2 volume ≤ B i) :
    let U (x : Space) := ∑ i ∈ s, (freq⁻¹)^i • u i x
    MemLp (iteratedFDeriv ℝ m U) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ m U) 2 volume ≤ (freq⁻¹)^j*∑ i ∈ s,B i := by
  intro U
  let V (i : ℕ) := (freq⁻¹)^i • u i
  let J (i : ℕ) := (freq⁻¹)^i • iteratedFDeriv ℝ m (u i)
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hV (i : ℕ) (hi : i ∈ s) : ContDiff ℝ ∞ (V i) :=
    (hU i hi).const_smul ((freq⁻¹)^i : ℝ)
  have hEq : iteratedFDeriv ℝ m U = ∑ i ∈ s,J i := by
    funext x
    change iteratedFDeriv ℝ m (fun y => ∑ i ∈ s,V i y) x = _
    rw [Finset.sum_apply,iteratedFDeriv_fun_sum_apply (fun i hi => ((hV i hi).of_le hm).contDiffAt)]
    apply Finset.sum_congr rfl
    intro i hi
    exact iteratedFDeriv_const_smul_apply ((hU i hi).of_le hm).contDiffAt
  have hf₀ := zero_le_one.trans hf
  have hInv₀ : 0 ≤ freq⁻¹ := inv_nonneg.mpr hf₀
  have hInv : freq⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
  have hJ (i : ℕ) (hi : i ∈ s) : MemLp (J i) 2 volume ∧ lpNorm (J i) 2 volume ≤ (freq⁻¹)^j*B i := by
    obtain ⟨hM,hL⟩ := hLp i hi
    refine ⟨hM.const_smul _,?_⟩
    dsimp only [J]
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (pow_nonneg hInv₀ i)]
    exact mul_le_mul (pow_le_pow_of_le_one hInv₀ hInv (hIndex i hi)) hL lpNorm_nonneg
      (pow_nonneg hInv₀ _)
  rw [hEq]
  refine ⟨memLp_finsetSum' s (f := J) (fun i hi => (hJ i hi).1),?_⟩
  exact (lpNorm_sum_le (fun i hi => (hJ i hi).1) (by norm_num)).trans
    ((Finset.sum_le_sum (fun i hi => (hJ i hi).2)).trans_eq (Finset.mul_sum _ _ _).symm)

set_option maxHeartbeats 15000000 in
theorem ClosedSoundProfilePrefix.historySlice_incrementTensor
    {T a R G D freq : ℝ} {N : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (ha : 0 ≤ a) (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq)
    (t : Icc (0:ℝ) T) (hAmp : 0 < amp t) (m : ℕ)
    (hφ : ContDiff ℝ ∞ (fun x => φ (t,x)))
    (hPhase : ∀ n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n P.A G) :
    let B := (2:ℝ)^15*P.A
    let L := G*(D*(4*(4*P.r))+2)*Real.exp B
    let C (H : ℝ) := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))*(H*(4*P.r)*Real.exp B)*weight m B L
    let f (x : Space) := soundFibreEquiv (∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i (t,x)+P.oscillation i ((t,x),freq*φ (t,x))))
    let J := iteratedFDeriv ℝ m f
    ContDiff ℝ ∞ f ∧ MemLp J 2 volume ∧ lpNorm J 2 volume ≤
      freq⁻¹*(amp t*freq^m*∑ i ∈ Finset.Icc 1 N,C (P.oscillationCap i 0))+
      (freq⁻¹)^2*∑ i ∈ Finset.Icc 2 (N-1),C (P.meanCap i 0) := by
  intro B L C f J
  let o (i : ℕ) (x : Space) := soundFibreEquiv (P.oscillation i ((t,x),freq*φ (t,x)))
  let μ (i : ℕ) (x : Space) := soundFibreEquiv (P.mean i (t,x))
  let O (x : Space) := ∑ i ∈ Finset.Icc 1 N,(freq⁻¹)^i • o i x
  let M (x : Space) := ∑ i ∈ Finset.Icc 2 (N-1),(freq⁻¹)^i • μ i x
  let g (x : Space) : SpaceTime × ℝ := ((t,x),freq*φ (t,x))
  have hg : ContDiff ℝ ∞ g := (contDiff_const.prodMk contDiff_id).prodMk (hφ.const_smul freq)
  have hO (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : ContDiff ℝ ∞ (o i) :=
    soundFibreEquiv.contDiff.comp ((P.oscillation_smooth i hi).comp_contDiff hg
      (fun x => ⟨⟨t.property,mem_univ x⟩,mem_univ _⟩))
  have hM (i : ℕ) (hi : i ∈ Finset.Icc 2 (N-1)) : ContDiff ℝ ∞ (μ i) := by
    have hi' := Finset.mem_Icc.mpr ⟨(by decide : (1:ℕ) ≤ 2).trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩
    exact soundFibreEquiv.contDiff.comp ((P.mean_smooth i hi').comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩))
  have hOs : ContDiff ℝ ∞ O := ContDiff.sum fun i hi => (hO i hi).const_smul _
  have hMs : ContDiff ℝ ∞ M := ContDiff.sum fun i hi => (hM i hi).const_smul _
  have hEq : f = O+M := by
    funext x
    have hMeans : (∑ i ∈ Finset.Icc 2 (N-1),(freq⁻¹)^i • μ i x) =
        ∑ i ∈ Finset.Icc 1 N,(freq⁻¹)^i • μ i x := by
      apply Finset.sum_subset
      · intro i hi
        obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      · intro i hi hn
        obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
        have he : i = 1 ∨ i = N := by
          simp only [Finset.mem_Icc,not_and_or] at hn
          omega
        rcases he with he | he
        · subst i
          simp only [μ,P.mean_first_zero,Pi.zero_apply,map_zero,smul_zero]
        · subst i
          simp only [μ,P.mean_incoming_zero,Pi.zero_apply,map_zero,smul_zero]
    simp only [f,O,M,o,μ,Pi.add_apply,map_sum,map_smul,map_add,smul_add,Finset.sum_add_distrib]
    rw [hMeans,add_comm]
  obtain ⟨hOsc,hMean⟩ := P.historySlice_spatialTensors ha hG hD hf t hAmp m hφ hPhase
  obtain ⟨hLpO,hNormO⟩ := lpNorm_historyProfileSum_iteratedFDeriv hf m 1 (Finset.Icc 1 N)
    (fun i hi => (Finset.mem_Icc.mp hi).1) o (fun i => amp t*freq^m*C (P.oscillationCap i 0)) hO hOsc
  obtain ⟨hLpM,hNormM⟩ := lpNorm_historyProfileSum_iteratedFDeriv hf m 2 (Finset.Icc 2 (N-1))
    (fun i hi => (Finset.mem_Icc.mp hi).1) μ (fun i => C (P.meanCap i 0)) hM hMean
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hJ : J = iteratedFDeriv ℝ m O+iteratedFDeriv ℝ m M := by
    rw [show J = iteratedFDeriv ℝ m f from rfl,hEq]
    funext x
    exact iteratedFDeriv_add_apply ((hOs.of_le hm).contDiffAt) ((hMs.of_le hm).contDiffAt)
  rw [hJ]
  refine ⟨hEq.symm ▸ hOs.add hMs,hLpO.add hLpM,(lpNorm_add_le hLpO (by norm_num)).trans (add_le_add ?_ hNormM)⟩
  rw [Finset.mul_sum]
  simpa only [pow_one] using hNormO

end ChaplyginBlowup.Acoustic
