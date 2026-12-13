import ChaplyginBlowup.FirstPacketPreparedCurvatureBounds
import ChaplyginBlowup.ClosedTimeSupIntegrability
import ChaplyginBlowup.PreparedPacketResidualMarginsAtFrequency
import ChaplyginBlowup.SoundEnthalpyPhysicalHessianReadout
import ChaplyginBlowup.SoundProfileExpansion
import ChaplyginBlowup.AcousticOriginalResidualIdentity
import ChaplyginBlowup.JacobiPhysicalCoefficients

/-! The first finite candidate carries the trial's effective curvature.
Use the mass residual and the differentiated momentum residual of the
same physical representative supplied by the Newton graphs. -/

noncomputable section

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff ENNReal Interval RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

/-! Local versions of the physical mass, momentum and margin estimates
from the prepared-packet proof, for the same residual on the closed slab. -/

private theorem relativeMassResidual_inv_sound_eq_neg_soundResidual_div
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime} (hc : c z ≠ 0) :
    relativeMassResidual (fun y => (c y)⁻¹) v z = -(soundResidual v c z).2/c z := by
  rw [relativeMassResidual_inv_sound_of_ne_zero hc,soundResidual]
  field_simp
  ring

set_option maxHeartbeats 5000000 in
private theorem momentumResidual_inv_sound_eq_soundResidual_fst
    {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) :
    momentumResidual (fun y => (c y)⁻¹) v z = (soundResidual v c z).1 := by
  have hH : chaplyginEnthalpy (fun y => (c y)⁻¹) = fun y => (1-c y^2)/2 := by
    funext y
    simp only [chaplyginEnthalpy,inv_inv]
  have hNumerator : DifferentiableAt ℝ (fun y => 1-c y^2) z := (hc.pow 2).const_sub 1
  have hD : DifferentiableAt ℝ (fun y => (1-c y^2)/2) z := by
    simpa only [div_eq_mul_inv] using hNumerator.mul_const (2:ℝ)⁻¹
  have hSlice : DifferentiableAt ℝ (fun x : Space => c (z.1,x)) z.2 :=
    hc.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  rw [momentumResidual,hH,spatialGradient_slice hD,soundResidual,spatialGradient_slice hc,
    enthalpy_gradient_of_soundSpeed hSlice]
  simp only [neg_smul,sub_eq_add_neg]

set_option maxHeartbeats 8500000 in
/-- The scalar mass residual takes the zeroth-order power. The spatial
momentum derivative loses one frequency through the same moving angle. -/
private theorem preparedPacket_physical_residual_caps {T freq d B Cmass Cmom : ℝ}
    (hf : 1 ≤ freq) (hd : 0 < d) (hmass : 0 ≤ Cmass) (hmom : 0 ≤ Cmom)
    (N : ℕ) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ) (Q : SoundProfile)
    (hc : ContDiff ℝ 1 c) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (z : SpaceTime) := (c z)⁻¹
    (∀ z ∈ S, d ≤ c z) →
    ContDiffOn ℝ ∞ φ S →
    ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) →
    (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) →
    (∀ (t : I) (y : Space × ℝ),
      ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom) →
    ∀ (t : I) x,
      |relativeMassResidual ρ v (t,x)| ≤ (freq⁻¹)^N*(Cmass/d) ∧
      ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤
        (freq⁻¹)^N*(freq*(max 1 B*Cmom)) := by
  intro I S ρ hcLower hφ hQ identity phaseCap massCap momCap t x
  have hp := zero_lt_one.trans_le hf
  have hN : 0 ≤ (freq⁻¹)^N := pow_nonneg (inv_nonneg.mpr hp.le) _
  have slice (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
  let θ (y : Space) : Space × ℝ := (y,freq*φ (t,y))
  let E (y : Space × ℝ) : Space := (Q ((t,y.1),y.2)).fst
  constructor
  · have cpos := hd.trans_le (hcLower (t,x) (slice x))
    rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div cpos.ne',
      identity (slice x)]
    change |-((freq⁻¹)^N*(Q ((t,x),freq*φ (t,x))).snd) / c (t,x)| ≤ _
    rw [abs_div,abs_neg,abs_mul,abs_of_nonneg hN,abs_of_pos cpos]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div₀ hmass (massCap t (θ x)) hd (hcLower (t,x) (slice x))) hN
  · have mom (y : Space) : momentumResidual ρ v (t,y) = (freq⁻¹)^N • E (θ y) := by
      rw [momentumResidual_inv_sound_eq_soundResidual_fst (hc.differentiable one_ne_zero (t,y))]
      exact congrArg Prod.fst (identity (slice y))
    have phiSmooth : ContDiff ℝ ∞ (fun y : Space => φ (t,y)) :=
      contDiffOn_univ.mp (hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun y _ => slice y))
    have eSmooth : ContDiff ℝ ∞ E :=
      contDiffOn_univ.mp (hQ.fst.comp
        (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
        (fun y _ => ⟨slice y.1,mem_univ _⟩))
    let J := (ContinuousLinearMap.id ℝ Space).prod
      (freq • fderiv ℝ (fun y : Space => φ (t,y)) x)
    have hθ : HasFDerivAt θ J x :=
      (hasFDerivAt_id x).prodMk ((phiSmooth.differentiable (by simp) x).hasFDerivAt.const_smul freq)
    have hJ : ‖J‖ ≤ freq*max 1 B := by
      rw [show ‖J‖ = _ from opNorm_prod ..]
      apply max_le
      · exact norm_id_le.trans (one_le_mul_of_one_le_of_one_le hf (le_max_left _ _))
      · rw [norm_smul,Real.norm_of_nonneg hp.le]
        exact mul_le_mul_of_nonneg_left ((phaseCap t x).trans (le_max_right _ _)) hp.le
    have der := (((eSmooth.differentiable (by simp) (θ x)).hasFDerivAt.comp x hθ).const_smul ((freq⁻¹)^N))
    change ‖fderiv ℝ (fun y => momentumResidual ρ v (t,y)) x‖ ≤ _
    rw [funext mom]
    change ‖fderiv ℝ (((freq⁻¹)^N) • (E ∘ θ)) x‖ ≤ _
    rw [der.fderiv,norm_smul,Real.norm_of_nonneg hN]
    apply mul_le_mul_of_nonneg_left _ hN
    exact (((fderiv ℝ E (θ x)).opNorm_comp_le J).trans
      (mul_le_mul (momCap t (θ x)) hJ (norm_nonneg _) hmom)).trans_eq (by ring)


private theorem preparedPacket_curvature_margin {T η K Rγ : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hη₈ : η < 1/8) (hK : 0 ≤ K)
    (hMass : Rγ ≤ η) (hCurvature : K*T^2/Real.pi^2 ≤ 1-3*η) :
    2*η ≤ 1-(K*T^2/Real.pi^2)*Real.exp Rγ ∧ (T/Real.pi)*Real.exp (Rγ/2) ≤ T := by
  have hη₁ : 0 < 1-η := by linarith only [hη₈]
  have hK₀ : 0 ≤ K*T^2/Real.pi^2 := by positivity
  have hExp : Real.exp η ≤ (1-η)⁻¹ := by
    have hLo : 1-η ≤ Real.exp (-η) := by
      linarith only [Real.add_one_le_exp (-η)]
    rw [Real.exp_neg] at hLo
    rw [← one_div]
    apply (le_div_iff₀ hη₁).mpr
    have h := mul_le_mul_of_nonneg_left hLo (Real.exp_nonneg η)
    rw [mul_inv_cancel₀ (Real.exp_pos η).ne'] at h
    exact h
  have hBound : (K*T^2/Real.pi^2)*Real.exp Rγ ≤ (1-3*η)/(1-η) := by
    rw [div_eq_mul_inv (1-3*η) (1-η)]
    exact mul_le_mul hCurvature ((Real.exp_le_exp.mpr hMass).trans hExp) (Real.exp_nonneg _) (hK₀.trans hCurvature)
  have hFrac : (1-3*η)/(1-η) ≤ 1-2*η := by
    exact (div_le_iff₀ hη₁).mpr (by nlinarith only [sq_nonneg η])
  have hUpper : Real.exp (Rγ/2) ≤ Real.pi := by
    have hHalf : Rγ/2 ≤ η := by linarith only [hMass,hη]
    have hRecip : (1-η)⁻¹ ≤ 3 := by
      rw [← one_div]
      exact (div_le_iff₀ hη₁).mpr (by linarith only [hη₈])
    exact (Real.exp_le_exp.mpr hHalf).trans (hExp.trans (hRecip.trans Real.pi_gt_three.le))
  refine ⟨?_,?_⟩
  · linarith only [hBound.trans hFrac]
  · calc
      _ ≤ (T/Real.pi)*Real.pi := mul_le_mul_of_nonneg_left hUpper (div_nonneg hT Real.pi_pos.le)
      _ = T := div_mul_cancel₀ T Real.pi_ne_zero


set_option maxRecDepth 8000 in
set_option maxHeartbeats 18000000 in
theorem FirstPacketPreparedCurvature.trial_effective_curvature_from_mass_supremum
    {T μ X z C η P B Cmass Cmom J : ℝ} {U : SpaceTime → SoundState}
    (prepared : FirstPacketPreparedCurvature T μ X z C η U)
    (hT : 0 < T) (hC : 0 ≤ C) (hη : 0 < η) (hη₈ : η < 1/8) (hP : 2 ≤ P)
    (hmass : 0 ≤ Cmass) (hmom : 0 ≤ Cmom) (hJ : 0 ≤ J)
    (N : ℕ) (hN : 6 ≤ N) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ) (Q : SoundProfile)
    (hc : ContDiff ℝ 2 c) (_hv : ContDiff ℝ 2 v) :
    let freq := outerLayerFrequency z 0
    let Y := Real.exp (z^(3/2:ℝ)/4)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (w : SpaceTime) := (c w)⁻¹
    let Rγ := ∫ t in (0:ℝ)..T, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space)
    B ≤ Y → Cmass ≤ Y → Cmom ≤ Y → J ≤ Y →
    EqOn (fun w => (v w,c w)) U S →
    (∀ w ∈ S, (1:ℝ)/2 ≤ c w ∧ c w ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun w => (freq⁻¹)^N • Q (phaseGraph freq φ w)) S →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) →
    (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) →
    (∀ (t : I) (y : Space × ℝ),
      ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom) →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ J) →
    ∃ M K : ℝ, 0 ≤ M ∧ M ≤ 1 ∧ 0 ≤ K ∧ T*M ≤ η ∧
      (∀ (t : I) x, |relativeMassResidual ρ v (t,x)| ≤ M) ∧
      Rγ ≤ T*M ∧
      (∀ᵐ w ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v w q,q⟫_ℝ ≤ K*‖q‖^2) ∧
      K*T^2/Real.pi^2 ≤ 1-3*η ∧
      2*η ≤ 1-(K*T^2/Real.pi^2)*Real.exp Rγ ∧
      (T/Real.pi)*Real.exp (Rγ/2) ≤ T := by
  intro freq Y I S ρ Rγ hB hMassPay hMomPay hJPay rep range hφ hQ equation phaseCap massCap momCap jacCap
  obtain ⟨hY,hFreq,_,hTY,hMassGate,hErrorGate,hParent,lead,tail,soundCap,hLead,hLeading,
      hTail,hTailY,_,_,point⟩ := prepared
  change Y^4 = freq at hFreq
  have hy : 1 ≤ Y := one_le_two.trans hY
  have hf : 1 ≤ freq := by rw [← hFreq]; exact one_le_pow₀ hy
  let M := (freq⁻¹)^N*(Cmass/(1/2))
  let E := (freq⁻¹)^N*(freq*(max 1 B*Cmom))
  let H := C*μ^2+lead+tail*(freq⁻¹+(freq⁻¹)^2)
  let K := H+(M*J+E)
  have hessian (t : I) (x q : Space) :
      ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x) q,q⟫_ℝ ≤ H*‖q‖^2 := by
    have agree (y : Space) : c (t,y) = (U (t,y)).snd :=
      congrArg Prod.snd (rep (show ((t:ℝ),y) ∈ S from ⟨t.property,mem_univ y⟩))
    rw [velocityJacobian_spatialGradient_enthalpy_of_slice_representative
      (c := Prod.snd ∘ U) (representative := c) t x (fun y => hc.differentiable (by decide) (t,y)) agree]
    simpa only [H,freq,Function.comp_apply,inv_pow] using (point t x).2.2.2.2 q
  obtain ⟨massTime,residualTime,tailTime⟩ := preparedPacket_residual_margins_of_quarter_frequency
    hf hy hFreq hη hMassGate hErrorGate hT.le hTY hB hmass hMassPay hmom hMomPay hJ hJPay hTail hTailY N hN
  have parentTime : (C*μ^2)*T^2/Real.pi^2 ≤ 1-4*η := by
    linarith only [hParent,hη₈]
  have hTailTime : tail*(freq⁻¹+(freq⁻¹)^2)*T^2/Real.pi^2 ≤ η/4 := by
    simpa only [inv_pow] using tailTime
  have freqPos := zero_lt_one.trans_le hf
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hYn : Y ≤ freq := by
    rw [← hFreq]
    simpa only [pow_one] using (pow_le_pow_right₀ hy (by decide : 1 ≤ 4))
  have hPower : (freq⁻¹)^N ≤ (freq⁻¹)^2 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr freqPos.le) (inv_le_one_of_one_le₀ hf) (by omega)
  have smallMass : M ≤ 2/freq := calc
    _ ≤ (freq⁻¹)^2*(freq/(1/2)) := mul_le_mul hPower
      (div_le_div_of_nonneg_right (hMassPay.trans hYn) (by norm_num))
      (div_nonneg hmass (by norm_num)) (by positivity)
    _ = _ := by field_simp [freqPos.ne'] <;> ring
  have hM₁ : M ≤ 1 := smallMass.trans
    (((div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 12) freqPos.le).trans hMassGate).trans
      (hη₈.trans (by norm_num)).le)
  have caps := preparedPacket_physical_residual_caps hf (by norm_num : (0:ℝ) < 1/2)
    hmass hmom N v c φ Q (hc.of_le (by norm_num)) (fun w hw => (range w hw).1)
    hφ hQ equation phaseCap massCap momCap
  let γ := relativeMassResidual ρ v
  have hGraph : ContinuousOn (phaseGraph freq φ) S :=
    continuousOn_id.prodMk (continuousOn_const.mul hφ.continuousOn)
  have hMaps : MapsTo (phaseGraph freq φ) S (S ×ˢ (univ : Set ℝ)) :=
    fun w hw => ⟨hw,mem_univ (freq*φ w)⟩
  have hResidual : ContinuousOn (soundResidual v c) S :=
    ((hQ.continuousOn.comp hGraph hMaps).const_smul ((freq⁻¹)^N)).congr equation
  have cPositive (w : SpaceTime) (hw : w ∈ S) : 0 < c w :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (range w hw).1
  have hγ : ContinuousOn γ S := by
    have expression : ContinuousOn (fun w => -(soundResidual v c w).snd/c w) S :=
      hResidual.snd.neg.div hc.continuous.continuousOn (fun w hw => (cPositive w hw).ne')
    exact expression.congr (fun w hw =>
      relativeMassResidual_inv_sound_eq_neg_soundResidual_div (cPositive w hw).ne')
  have massIntegral : Rγ ≤ T*M :=
    (intervalIntegrable_lpNorm_top_of_closed_continuous (volume : Measure Space) hT.le hM hγ
      (fun t ht x => (caps ⟨t,ht⟩ x).1)).2
  have hK : 0 ≤ K := by
    have hMax : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
    dsimp only [K,H,M,E]
    positivity
  have sign : ∀ᵐ w ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v w q,q⟫_ℝ ≤ K*‖q‖^2 := by
    have interior := ae_restrict_mem (μ := (volume : Measure SpaceTime))
      ((measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) T)).prod
        (MeasurableSet.univ : MeasurableSet (univ : Set Space)))
    filter_upwards [interior] with w hw q
    let t : I := ⟨w.1,Ioo_subset_Icc_self hw.1⟩
    let A := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) w
    let R := γ w • velocityJacobian v w-velocityJacobian (momentumResidual ρ v) w
    have hΓJ : ‖γ w • velocityJacobian v w‖ ≤ M*J := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (caps t w.2).1 (jacCap t w.2) (norm_nonneg _) hM
    have hR : ‖R‖ ≤ M*J+E := (norm_sub_le _ _).trans (add_le_add hΓJ (caps t w.2).2)
    have split : jacobiCurvature ρ v w = A+R := by
      unfold A R γ jacobiCurvature
      abel
    have tailBound : ⟪R q,q⟫_ℝ ≤ (M*J+E)*‖q‖^2 := calc
      _ ≤ |⟪R q,q⟫_ℝ| := le_abs_self _
      _ ≤ ‖R q‖*‖q‖ := abs_real_inner_le_norm _ _
      _ ≤ ((M*J+E)*‖q‖)*‖q‖ := mul_le_mul_of_nonneg_right (R.le_of_opNorm_le hR q) (norm_nonneg _)
      _ = _ := by ring
    rw [← jacobiCurvature_quadratic_eq,split,add_apply,inner_add_left]
    exact (add_le_add (hessian t w.2 q) tailBound).trans_eq (by dsimp only [K]; ring)
  have coercivity : K*T^2/Real.pi^2 ≤ 1-3*η := calc
    _ = (C*μ^2)*T^2/Real.pi^2+lead*T^2/Real.pi^2+
        (tail*(freq⁻¹+(freq⁻¹)^2))*T^2/Real.pi^2+(M*J+E)*T^2/Real.pi^2 := by
      dsimp only [K,H]
      ring
    _ ≤ (1-4*η)+η/2+η/4+η/4 :=
      add_le_add (add_le_add (add_le_add parentTime hLeading) hTailTime) residualTime
    _ = _ := by ring
  obtain ⟨margin,poincare⟩ :=
    preparedPacket_curvature_margin hT.le hη hη₈ hK (massIntegral.trans massTime) coercivity
  exact ⟨M,K,hM,hM₁,hK,massTime,fun t x => (caps t x).1,massIntegral,sign,coercivity,margin,poincare⟩

def FirstPacketTrialCurvatureAndResidual (T μ X z C η : ℝ)
    (U : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (Q : SoundProfile) : Prop :=
  let I := Icc (0:ℝ) T
  let Y := Real.exp (z^(3/2:ℝ)/4)
  FirstPacketPreparedCurvature T μ X z C η U ∧
    ∃ B Cmass Cmom : ℝ,
      0 ≤ B ∧ 0 ≤ Cmass ∧ 0 ≤ Cmom ∧ B ≤ Y ∧ Cmass ≤ Y ∧ Cmom ≤ Y ∧
      (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) ∧
      (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) ∧
      ∀ (t : I) (y : Space × ℝ),
        ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- The prepared phase and residual give the mass and effective curvature
inputs of the trial on the graph's own physical representatives. -/
theorem FirstPacketTrialCurvatureAndResidual.of_physical_representatives
    {T μ X z C η P : ℝ} {U : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {Q : SoundProfile}
    (prepared : FirstPacketTrialCurvatureAndResidual T μ X z C η U φ Q)
    (hT : 0 < T) (hC : 0 ≤ C) (hη : 0 < η) (hη₈ : η < 1/8) (hP : 2 ≤ P)
    (paid : P^276 ≤ Real.exp (z^(3/2:ℝ)/4)) (N : ℕ) (hN : 6 ≤ N)
    (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v) :
    let freq := outerLayerFrequency z 0
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (w : SpaceTime) := (c w)⁻¹
    let Rγ := ∫ t in (0:ℝ)..T, lpNorm (fun x => relativeMassResidual ρ v (t,x)) ∞ (volume : Measure Space)
    EqOn (fun w => (v w,c w)) U S →
    (∀ w ∈ S, (1:ℝ)/2 ≤ c w ∧ c w ≤ 2) →
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun w => (freq⁻¹)^N • Q (phaseGraph freq φ w)) S →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖+1 ≤ P) →
    ∃ M K : ℝ, 0 ≤ M ∧ M ≤ 1 ∧ 0 ≤ K ∧ T*M ≤ η ∧
      (∀ (t : I) x, |relativeMassResidual ρ v (t,x)| ≤ M ∧
        |relativeMassResidual ρ v (t,x)|+1 ≤ P) ∧
      Rγ ≤ T*M ∧
      (∀ᵐ w ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v w q,q⟫_ℝ ≤ K*‖q‖^2) ∧
      K*T^2/Real.pi^2 ≤ 1-3*η ∧
      2*η ≤ 1-(K*T^2/Real.pi^2)*Real.exp Rγ ∧
      (T/Real.pi)*Real.exp (Rγ/2) ≤ T := by
  intro freq I S ρ Rγ eq bound hφ hQ residual jacobian
  obtain ⟨curv,B,Cmass,Cmom,_hB,hMass,hMom,phasePay,massPay,momentumPay,hPhase,hMassCap,hMomCap⟩ := prepared
  have hP₁ := (by norm_num : (1:ℝ) ≤ 2).trans hP
  have hPpow : P ≤ P^276 := by
    simpa only [pow_one] using pow_le_pow_right₀ hP₁ (by decide : (1:ℕ) ≤ 276)
  have hPaid : P ≤ Real.exp (z^(3/2:ℝ)/4) := hPpow.trans paid
  have hInv : P⁻¹ ≤ (1/2:ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hP
  have state (w : SpaceTime) (hw : w ∈ S) : (1:ℝ)/2 ≤ c w ∧ c w ∈ Icc P⁻¹ P :=
    ⟨(bound w hw).1,hInv.trans (bound w hw).1,(bound w hw).2.trans hP⟩
  have jac (t : I) (x : Space) : ‖velocityJacobian v (t,x)‖ ≤ P :=
    (le_add_of_nonneg_right zero_le_one).trans (jacobian t x)
  obtain ⟨M,K,hM,hM₁,hK,hTM,hCap,hIntegral,hSign,hCoerce,hMargin,hPoincare⟩ :=
    curv.trial_effective_curvature_from_mass_supremum hT hC hη hη₈ hP hMass hMom (zero_le_one.trans hP₁)
      N hN v c φ Q hc hv phasePay massPay momentumPay hPaid eq state
      hφ hQ residual hPhase hMassCap hMomCap jac
  refine ⟨M,K,hM,hM₁,hK,hTM,fun t x => ⟨hCap t x,?_⟩,hIntegral,hSign,hCoerce,hMargin,hPoincare⟩
  linarith only [hCap t x,hM₁,hP]

end ChaplyginBlowup.Seed
