import ChaplyginBlowup.PreparedPacketHistorySobolev
import ChaplyginBlowup.ManuscriptHistoryAfterExactCorrection

/-! Combine the oscillatory and mean contributions of the actual finite sum
with its exact correction on the previously constructed time interval. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev Sobolev

set_option maxHeartbeats 18000000 in
theorem ClosedSoundProfilePrefix.exists_exactHistory_of_completedPrefix
    {S Told T a Rmean Rcorr G D freq α loss cost : ℝ} {N : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a Rmean N N X normal K old φ amp lead)
    {hT : 0 < T} {hOld : 0 < Told} (hS : 0 ≤ S) (hST : S ≤ T) (hSOld : S ≤ Told)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ Rcorr) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hf : 4 ≤ freq) (hα : 0 < α) (q : ℕ) (hCutoff : loss+4 ≤ (N:ℝ))
    {vOld v : SpaceTime → Space} {cOld c : SpaceTime → ℝ}
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (PcOld : ClosedBackgroundSobolevPath hOld cOld 1) (PvOld : ClosedBackgroundSobolevPath hOld vOld 0)
    (updated : Icc (0:ℝ) T → Space → AcousticFibre)
    (ζ : ℝ → Space → AcousticFibre)
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    let I := Icc (0:ℝ) S
    let j (t : I) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    let V (w : SpaceTime) := ∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i w+P.oscillation i (w,freq*φ w))
    let B := (2:ℝ)^15*P.A
    let L := G*(D*(4*(4*P.r))+2)*Real.exp B
    let C (m : ℕ) (H : ℝ) := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))*(H*(4*P.r)*Real.exp B)*
      weight m B (max 1 L)
    let M := (2:ℝ)^(q+1)*(2:ℝ)^q
    let W := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    let approx (t : Icc (0:ℝ) T) (x : Space) := soundPerturbation v c (t,x)
    let prev (t : I) (x : Space) := soundPerturbation vOld cOld (t,x)
    EqOn (fun w => (v w,c w)) (fun w => old w+V w) (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
    EqOn (fun w => (vOld w,cOld w)) old (I ×ˢ (univ : Set Space)) →
    (∀ t : I, amp (j t) = α) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => φ (t,x))) →
    (∀ (t : I) n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n P.A G) →
    (∀ (t : Icc (0:ℝ) T) x, ζ t x = updated t x-approx t x) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a Rcorr x • ζ t x) →
    M*(2:ℝ)^q*(∑ i ∈ Finset.Icc 1 N,C q (P.oscillationCap i 0)) ≤ Real.exp cost →
    M*(2:ℝ)^q*(∑ i ∈ Finset.Icc 2 (N-1),C q (P.meanCap i 0)) ≤ Real.exp cost →
    cost+Real.log α+(q:ℝ)*Real.log freq ≤ -2*Real.log freq →
    cost ≤ (1/4:ℝ)*Real.log freq →
    angularFourierFactor*‖spatialSobolevTraceSize U q‖ ≤ freq^(-(N:ℝ)+loss) →
    M*W/angularFourierFactor ≤ freq →
    ∃ (Bₕ : List Space → Trace S (HilbertSpatialL2 ℝ)) (Vₕ : List Space → Trace S (HilbertSpatialL2 Space)),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Bₕ l t)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Vₕ l t)) ∧
      (∀ t, (Bₕ [] t : Space → ℝ) =ᵐ[volume] fun x => (updated (j t) x-prev t x).fst) ∧
      (∀ t, (Vₕ [] t : Space → Space) =ᵐ[volume] fun x => (updated (j t) x-prev t x).snd) ∧
      ∀ m ≤ q, ‖spatialSobolevTraceSize Bₕ m‖+‖spatialSobolevTraceSize Vₕ m‖ ≤ freq⁻¹ := by
  intro I j V B L C M W approx prev hApprox hPrev hAmp hPhase hGeo hDifference hRep hOsc hMean
    hLeadingLog hCostLog hError hFreq
  have hf₁ : (1:ℝ) ≤ freq := (by norm_num : (1:ℝ) ≤ 4).trans hf
  have hf₀ := zero_lt_one.trans_le hf₁
  have hinv := inv_nonneg.mpr hf₀.le
  have hαPay : Real.exp cost*α*freq^q ≤ freq^(-2:ℝ) := by
    calc
      _ = Real.exp (cost+Real.log α+(q:ℝ)*Real.log freq) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log hα,Real.exp_nat_mul,Real.exp_log hf₀]
      _ ≤ Real.exp (-2*Real.log freq) := Real.exp_le_exp.mpr hLeadingLog
      _ = _ := by rw [Real.rpow_def_of_pos hf₀,mul_comm]
  have hMeanPay : Real.exp cost*(freq^2)⁻¹ ≤ freq^(-7/4:ℝ) := by
    have hExp : Real.exp cost ≤ freq^(1/4:ℝ) := by
      rw [Real.rpow_def_of_pos hf₀,mul_comm]
      exact Real.exp_le_exp.mpr hCostLog
    calc
      _ ≤ freq^(1/4:ℝ)*(freq^2)⁻¹ := mul_le_mul_of_nonneg_right hExp (by positivity)
      _ = freq^(1/4:ℝ)*freq^(-2:ℝ) := by rw [Real.rpow_neg hf₀.le,Real.rpow_ofNat]
      _ = _ := by rw [← Real.rpow_add hf₀]; norm_num
  obtain ⟨A,hA,hA₀,hCap⟩ := P.exists_historySobolev_of_completedPrefix hST hSOld ha hG hD hf₁ hα.le
    Pc Pv PcOld PvOld hApprox hPrev (fun t => (hAmp t).symm ▸ ⟨hα,le_rfl⟩) hPhase hGeo
  let o := ∑ i ∈ Finset.Icc 1 N,C q (P.oscillationCap i 0)
  let p := ∑ i ∈ Finset.Icc 2 (N-1),C q (P.meanCap i 0)
  let leading := (2:ℝ)^q*(freq⁻¹*(α*freq^q*o))
  let mean := (2:ℝ)^q*((freq⁻¹)^2*p)
  have hAq : ‖spatialSobolevTraceSize A q‖ ≤ leading+mean := calc
    _ ≤ (2:ℝ)^q*(freq⁻¹*(α*freq^q*o)+(freq⁻¹)^2*p) := hCap q
    _ = _ := by dsimp only [leading,mean]; rw [mul_add]
  have hLead : M*leading ≤ freq^(-2:ℝ) := calc
    _ = (M*(2:ℝ)^q*o)*(α*freq^q)*freq⁻¹ := by unfold leading; ring
    _ ≤ Real.exp cost*(α*freq^q)*freq⁻¹ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hOsc (mul_nonneg hα.le (pow_nonneg hf₀.le _))) hinv
    _ ≤ Real.exp cost*(α*freq^q) := mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ hf₁)
    _ ≤ _ := by simpa only [mul_assoc] using hαPay
  have hMean' : M*mean ≤ freq^(-7/4:ℝ) := calc
    _ = (M*(2:ℝ)^q*p)*(freq^2)⁻¹ := by unfold mean; rw [inv_pow]; ring
    _ ≤ Real.exp cost*(freq^2)⁻¹ := mul_le_mul_of_nonneg_right hMean (by positivity)
    _ ≤ _ := hMeanPay
  have hCorrectionRep (t : Icc (0:ℝ) T) : (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a Rcorr x • (updated t x-approx t x) := by
    simpa only [hDifference] using hRep t
  obtain ⟨Bₕ,Vₕ,hB,hV,hB₀,hV₀,hSize⟩ := exists_manuscriptHistory_of_exactCorrection
    hS hST ha ha' hR hf N q q le_rfl hCutoff prev approx updated A U hA hU
    hA₀ hCorrectionRep hAq hLead hMean' hError hFreq
  exact ⟨Bₕ,Vₕ,hB,hV,hB₀,hV₀,fun m hm => (add_le_add
    (norm_spatialSobolevTraceSize_monotone Bₕ hm) (norm_spatialSobolevTraceSize_monotone Vₕ hm)).trans hSize⟩

end ChaplyginBlowup.Acoustic
