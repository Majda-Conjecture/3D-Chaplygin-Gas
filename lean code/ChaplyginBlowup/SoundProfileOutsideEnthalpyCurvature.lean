import ChaplyginBlowup.SoundProfileMeanWeightedSum
import ChaplyginBlowup.SoundProfilePhaseGraphOutsidePacket
import ChaplyginBlowup.SoundProfileMeanEnthalpyHessian
import ChaplyginBlowup.SoundProfileSoundTailHessian
import ChaplyginBlowup.RadialPowerEnvelope
import ChaplyginBlowup.ConjugatingWeightReciprocalDerivatives

/-! The actual finite enthalpy Hessian outside the transported packet
has the mean's radial tail, with both inverse powers of frequency. -/

noncomputable section

open Set Finset Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 18500000 in
theorem ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_outside_packet :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq Cc Gc Hc : ℝ} {N : ℕ} (hN : 2 ≤ N)
      {X normal : SpaceTime → Space} {K : Set Space} {v : SpaceTime → Space} {c φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp lead)
      (hT : 0 < T) (ha : 0 ≤ a) (ha' : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (t : Icc (0:ℝ) T) (hXY : ∀ y : Space, X (t,Y (t,y)) = y) (hX : ∀ y : Space, ‖X (t,y)‖ ≤ L*‖y‖)
      (x : Space) (hx : (ℓ/2)*L < ‖x‖),
      let c₀ (y : Space) := c (t,y)
      let U (y : Space) := (v (t,y),c (t,y))+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i (t,y)+P.oscillation i (phaseGraph freq φ (t,y)))
      let c₁ (y : Space) := (U y).snd
      let H (g : Space → ℝ) := fderiv ℝ (gradient g) x
      let ent (g : Space → ℝ) (y : Space) := (1-g y^2)/2
      let M := 9*C₀*(∑ i ∈ Finset.Icc 2 N, P.meanCap i 0)*weight 4 (max P.A 33) P.r
      ContDiff ℝ ∞ c₀ → c₀ x ≠ 0 → |c₀ x| ≤ Cc → ‖gradient c₀ x‖ ≤ Gc → ‖H c₀‖ ≤ Hc →
      ‖H (ent c₁)-H (ent c₀)‖ ≤ (Cc*M+M*(Hc+M)+M*Gc+(Gc+M)*M)*
        ((freq^2)⁻¹*radialPowerEnvelope a R ‖x‖) := by
  obtain ⟨C₀,hC,hMean⟩ := ClosedSoundProfilePrefix.meanSoundSum_weightedSpatialJets
  refine ⟨C₀,hC,?_⟩
  intro T a R ℓ L freq Cc Gc Hc N hN X normal K v c φ amp lead P hT ha ha' hR hf Y hL hK t hXY hX
    x hx c₀ U c₁ H ent M hc hc₀ hCval hGc hHc
  let χ := conjugatingWeight a R x
  let d (y : Space) := ∑ i ∈ Finset.Icc 2 N, (freq⁻¹)^i*(P.mean i (t,y)).snd
  let Z (y : Space) : SoundState := (v (t,y),c (t,y))+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • P.mean i (t,y)
  let δ := χ⁻¹*(freq^2)⁻¹
  have hχ : 0 < χ := conjugatingWeight_pos a R x
  have hinv : χ⁻¹ ≤ 1 := by
    calc
      χ⁻¹ = ‖χ⁻¹‖ := (Real.norm_of_nonneg (inv_nonneg.mpr hχ.le)).symm
      _ ≤ 1 := norm_conjugatingWeight_reciprocal_le_one ha R x
  have hf₀ := zero_lt_one.trans_le hf
  have hδ : 0 ≤ δ := mul_nonneg (inv_nonneg.mpr hχ.le) (inv_nonneg.mpr (sq_nonneg _))
  have hδ₁ : δ ≤ 1 := mul_le_one₀ hinv (inv_nonneg.mpr (sq_nonneg _))
    ((inv_le_one₀ (sq_pos_of_pos hf₀)).mpr (one_le_pow₀ hf))
  have hM : 0 ≤ M := by
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 2 N, P.meanCap i 0 := sum_nonneg (fun i _ => (P.caps_nonneg i 0).1)
    dsimp only [M,weight]
    positivity
  obtain ⟨hd,hJets⟩ := hMean P hT ha' hR hf t
  have hJ (m : ℕ) (hm : m ≤ 2) : ‖iteratedFDeriv ℝ m d x‖ ≤ M*δ := by
    have hW := weight_mono_order (P.exponent_nonneg.trans (le_max_left P.A (33:ℝ))) P.radius_one_le
      (Nat.add_le_add_right hm 2)
    have hPow : (3:ℝ)^m ≤ 9 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
    have hSum : 0 ≤ C₀*(∑ i ∈ Finset.Icc 2 N, P.meanCap i 0) :=
      mul_nonneg hC.le (sum_nonneg (fun i _ => (P.caps_nonneg i 0).1))
    have hr₀ := zero_le_one.trans P.radius_one_le
    have hwm : 0 ≤ weight (m+2) (max P.A 33) P.r := by unfold weight; positivity
    have hPay : (3:ℝ)^m*C₀*(∑ i ∈ Finset.Icc 2 N, P.meanCap i 0)*weight (m+2) (max P.A 33) P.r ≤ M := by
      simpa only [M,mul_assoc] using mul_le_mul (mul_le_mul_of_nonneg_right hPow hSum) hW hwm (by positivity)
    have hs := (hJets m x).trans (mul_le_mul_of_nonneg_right hPay (inv_nonneg.mpr (sq_nonneg _)))
    change χ*‖iteratedFDeriv ℝ m d x‖ ≤ M*(freq^2)⁻¹ at hs
    have h := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hχ.le)
    rw [← mul_assoc,inv_mul_cancel₀ hχ.ne',one_mul] at h
    exact h.trans_eq (by dsimp only [δ]; ring)
  have h₀ : |d x| ≤ M*δ := by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hJ 0 (by decide)
  have h₁ : ‖gradient d x‖ ≤ M*δ := by
    have h := hJ 1 (by decide)
    rw [norm_iteratedFDeriv_one,← toDual_gradient,(toDual ℝ Space).norm_map] at h
    exact h
  have h₂ : ‖H d‖ ≤ M*δ := (norm_fderiv_gradient_le_iteratedFDeriv d hd x).trans (hJ 2 le_rfl)
  have hOutside : U =ᶠ[𝓝 x] Z :=
    P.phaseGraph_eventuallyEq_mean_outside_packet (freq := freq) Y hL hK t hXY hX hx
  have hSnd : (fun y => (Z y).snd) = c₀+d := by
    funext y
    let F (i : ℕ) := (freq⁻¹)^i • P.mean i (t,y)
    have hSum : (∑ i ∈ Finset.Icc 1 N, F i).snd = ∑ i ∈ Finset.Icc 1 N, (F i).snd := map_sum (snd ℝ Space ℝ) _ _
    have hSet : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    change c₀ y+(∑ i ∈ Finset.Icc 1 N, F i).snd = _
    rw [hSum,hSet,sum_insert (by simp [Finset.mem_Icc])]
    simp only [F,P.mean_first_zero,Pi.zero_apply,smul_zero,Prod.snd_zero,zero_add,Prod.smul_snd,smul_eq_mul,Pi.add_apply,d]
  have hE : ent c₁ =ᶠ[𝓝 x] ent (c₀+d) := by
    filter_upwards [hOutside] with y hy
    change (1-(U y).snd^2)/2 = (1-(c₀+d) y^2)/2
    rw [hy,← congrFun hSnd y]
  have hTail := meanSoundEnthalpyHessian_le_of_weighted_jets hc hd x hc₀ hδ hδ₁ hM hM hM
    hCval hGc hHc h₀ h₁ h₂
  have hId : H (ent c₁) = H (ent (c₀+d)) := hE.gradient.fderiv_eq
  rw [hId]
  refine hTail.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · dsimp only [δ]
    exact (mul_le_mul_of_nonneg_right (inverse_conjugatingWeight_le_radialPowerEnvelope ha
      (zero_lt_one.trans_le hR) x) (inv_nonneg.mpr (sq_nonneg _))).trans_eq (mul_comm _ _)
  · have hG := (norm_nonneg _).trans hGc
    have hH := (norm_nonneg _).trans hHc
    have hC := (abs_nonneg _).trans hCval
    positivity

end ChaplyginBlowup.Acoustic
