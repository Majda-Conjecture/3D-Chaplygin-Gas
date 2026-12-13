import ChaplyginBlowup.PreparedPacketNewtonNeighborhood
import ChaplyginBlowup.PreparedPacketTrialGeneralExponentialBudget

/-! The actual closed Newton ball for general sound bounds. The radius is
chosen before the graph and all trials; the sound, residual and flow data
belong to the same physical representatives. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Sobolev TimeSobolev Variational Helmholtz

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
theorem exists_preparedPacket_trialNeighborhood_uniform_sound_bounds
    {B Cinv κ₀ Qmax : ℝ} (hB : 1 ≤ B) (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {T freq G a P₀ ε C η Rprev Rmean d Dsound ν : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G → 0 < d → 0 ≤ Dsound → 0 ≤ ν → ν < 1 → 1 < a → a ≤ (3:ℝ)/2 →
      0 < ε → 0 ≤ C → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
    let Y := Real.exp (B*G)
    2 ≤ P₀ → T ≤ P₀ → d⁻¹ ≤ P₀ → Dsound ≤ P₀ → C ≤ P₀ → Cinv ≤ P₀ → η⁻¹ ≤ P₀ → massEstimateConstant ≤ P₀ →
    Rprev ≤ P₀^276 → Rmean ≤ P₀^276 → P₀^276 ≤ Y →
    T⁻¹ ≤ Y → ε⁻¹ ≤ Y → (1-ν)⁻¹ ≤ Y →
    1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Y →
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P₀^276 ∧
    ∀ {K e M Q F Bflow : ℝ}, 0 ≤ K → 0 < e → 0 ≤ Q → 1 ≤ F → 0 ≤ Bflow →
      K ≤ Y → e⁻¹ ≤ Y → F ≤ Y → Bflow ≤ Y →
      T*M ≤ η → Q*T^2/Real.pi^2 ≤ 1-3*η →
    let p := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le p b),
      (∀ q, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+q),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b q) u = base) →
      ‖base‖ ≤ Y →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
      ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      (∀ t : I, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
      (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      (∀ (t : I) x, let z : SpaceTime := (t,x)
        d+e ≤ c z ∧ c z ≤ Dsound-e ∧ ‖v z‖+(1+ν)*e ≤ ν*c z ∧
          ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧
          ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ K) →
      (∀ (t : I) x, ‖v (t,x)‖+1 ≤ P₀ ∧ ‖velocityJacobian v (t,x)‖+1 ≤ P₀ ∧
        |relativeMassResidual (fun y => (c y)⁻¹) v (t,x)|+1 ≤ P₀) →
      ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M →
      (∀ᵐ z ∂slabVolume T, ∀ q : Space,
        ⟪effectiveJacobiCurvature (fun y => (c y)⁻¹) v z q,q⟫ ≤ Q*‖q‖^2) →
    ∀ (D : ℝ → ℝ), Measurable D → AntitoneOn D (Ioi 0) → (∀ r, 0 ≤ D r) →
      (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ D ‖x‖) →
      (let σ := (volume : Measure ℝ).restrict (Ioi 0)
       eLpNorm D 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 σ ≤ ENNReal.ofReal (3*ε/4)) →
      PreparedPacketClosedFlow T v F Bflow →
      ManuscriptNewtonTrialNeighborhood hT.le p d Dsound ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro d₀ k₀ dLow
  let Cjet := exists_scaledSoundTrial_commonPhysicalCaps.choose
  let Cres := (exists_scaledSoundTrialResidualPair_of_lifts bLin b 1 (by omega) hb).choose
  let funCost (q : ℕ) := (2:ℝ)^(2*(q+2))*(2:ℝ)^(4*(q+3)^3)/angularFourierFactor
  let fixed := max 27 (max (Real.exp 1)
    (max (max (funCost (bLin+4)) (funCost (bLin+2))) (2+angularFourierFactor*(1+Cres))))
  have fixed27 : 27 ≤ fixed := le_max_left _ _
  have fixedPos : 0 < fixed := (by norm_num : (0:ℝ) < 27).trans_le fixed27
  have fixed1 : 1 ≤ fixed := (by norm_num : (1:ℝ) ≤ 27).trans fixed27
  have fixedExp : Real.exp 1 ≤ fixed := (le_max_left _ _).trans (le_max_right _ _)
  have fixedFun : max (funCost (bLin+4)) (funCost (bLin+2)) ≤ fixed :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have fixedRes : 2+angularFourierFactor*(1+Cres) ≤ fixed :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let Bphys := Real.log fixed+2*B
  have log0 : 0 ≤ Real.log fixed := Real.log_nonneg fixed1
  have B0 := zero_le_one.trans hB
  let ball := exists_preparedPacket_trial_exponent_of_sound_bounds (Cjet := Cjet)
    exists_scaledSoundTrial_commonPhysicalCaps.choose_spec.1.le B0
  let γ : ℝ := ball.choose
  have hγ : 0 < γ := ball.choose_spec.1
  let scalar := @ball.choose_spec.2
  refine Exists.intro Bphys (Exists.intro γ
    ⟨add_nonneg log0 (mul_nonneg (by norm_num) B0),hγ,?_⟩)
  intro T freq G a P₀ ε C η Rprev Rmean d Dsound ν hT hf hG hLog hd hD hν hν₁ ha ha' hε hC hQmax hη hη₈ κle Y
    hP₀ T₀ d₀cap D₀cap C₀ inv₀ η₀ mass₀ prev mean Ppay timeInv εInv νInv Wcap
  have ha0 := zero_le_one.trans ha.le
  let selectedRadius := exists_preparedPacket_radius_before_weighted_trials_with_existing_radii
    hP₀ hT.le hd hD hC (zero_le_one.trans hi)
    hη ha0 ha' T₀ d₀cap D₀cap C₀ inv₀ η₀ mass₀ prev mean
  let R : ℝ := selectedRadius.choose
  have Rlo : max (max Rprev Rmean) (max T 1) ≤ R := selectedRadius.choose_spec.1
  have Rhi : R ≤ P₀^276 := selectedRadius.choose_spec.2.1
  let radius := @selectedRadius.choose_spec.2.2
  refine Exists.intro R ⟨Rlo,Rhi,?_⟩
  intro K e M Q F Bflow K0 he Q0 F1 Bflow0 Kcap eCap Fcap BflowCap massBudget curvatureBudget p I Z
    base lifts hNorm c v hc hv Pc Pv space rep state firstOrder massInt sign D meas mono D0 cover radial flow
  have hR : 1 ≤ R := (le_max_right T 1).trans ((le_max_right _ _).trans Rlo)
  have hTR : T ≤ R := (le_max_left T 1).trans ((le_max_right _ _).trans Rlo)
  have Y1 : 1 ≤ Y := Real.one_le_exp (mul_nonneg B0 (zero_le_one.trans hG))
  have Y0 := zero_le_one.trans Y1
  have P₀cap : P₀ ≤ Y := (le_self_pow₀ (one_le_two.trans hP₀) (by decide : (276:ℕ) ≠ 0)).trans Ppay
  let W := 1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ)
  have W0 : 0 ≤ W := by
    have a₁ : 0 ≤ a-1 := sub_nonneg.mpr ha.le
    have a₄ : 0 ≤ 4*a-1 := by linarith only [ha]
    dsimp only [W]
    positivity
  let δ := Cjet*(freq^6*Real.exp (-γ*G))
  let H := 3+(1+Dsound+K)/d+K*(1+Dsound)/d^2
  obtain ⟨δ0,δ1,δe,δMass,massTrial,curveTrial,radialTrial,flowTrial⟩ := @scalar
    freq G γ T K F Bflow R W e η ε M Q d Dsound hf hG hLog le_rfl hT.le K0
    (zero_le_one.trans F1) Bflow0 (zero_le_one.trans hR) W0 he hη hε hd hD
    (T₀.trans P₀cap) Kcap Fcap BflowCap (Rhi.trans Ppay) Wcap eCap (η₀.trans P₀cap) εInv
    (d₀cap.trans P₀cap) (D₀cap.trans P₀cap) massBudget curvatureBudget
  let P := fixed*Y^2
  have Ysq : Y ≤ Y^2 := by simpa only [pow_one] using pow_le_pow_right₀ Y1 (by decide : 1 ≤ 2)
  have fixedY : fixed*Y ≤ P := mul_le_mul_of_nonneg_left Ysq fixedPos.le
  have boundY : Y ≤ P := (le_mul_of_one_le_left Y0 fixed1).trans fixedY
  have boundFix : fixed ≤ P := (le_mul_of_one_le_right fixedPos.le Y1).trans fixedY
  have P2 : 2 ≤ P := (by norm_num : (2:ℝ) ≤ 27).trans (fixed27.trans boundFix)
  have freqP : freq ≤ P := calc
    _ = Real.exp (Real.log freq) := (Real.exp_log (zero_lt_one.trans_le hf)).symm
    _ ≤ Real.exp (B*G) := Real.exp_le_exp.mpr
      (hLog.trans (le_mul_of_one_le_left (zero_le_one.trans hG) hB))
    _ ≤ _ := boundY
  have logP : Real.log P ≤ Bphys*G := by
    dsimp only [P,Y,Bphys]
    rw [Real.log_mul fixedPos.ne' (pow_pos (Real.exp_pos _) 2).ne',Real.log_pow,Real.log_exp]
    have logPay := le_mul_of_one_le_right log0 hG
    push_cast
    nlinarith only [logPay]
  have logRes : Real.log (2+angularFourierFactor*(1+Cres)) ≤ Bphys := by
    have hCres := (exists_scaledSoundTrialResidualPair_of_lifts bLin b 1 (by omega) hb).choose_spec.1
    have harg : 0 < 2+angularFourierFactor*(1+Cres) := by
      have hF := angularFourierFactor_pos
      positivity
    exact (Real.log_le_log harg fixedRes).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) B0))
  have normP : ‖base‖+Real.exp (-γ*G) ≤ P^1 := by
    rw [pow_one]
    have ball : Real.exp (-γ*G) ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (zero_le_one.trans hG))
    calc
      _ ≤ Y+1 := add_le_add hNorm ball
      _ ≤ 2*Y := by linarith only [Y1]
      _ ≤ P := (mul_le_mul_of_nonneg_right (by linarith only [fixed27]) Y0).trans fixedY
  have resP : (K+(H+1)*δ)*(1+Dsound)+3*Dsound*(K+(H+1)*δ) ≤ P^1 := by
    rw [pow_one]
    have capA : K+H*δ+δ ≤ 3*Y := by linarith only [Kcap,δMass,δ1,Y1]
    have capD : 1+4*Dsound ≤ 5*Y := by linarith only [D₀cap.trans P₀cap,Y1]
    calc
      _ = (K+H*δ+δ)*(1+4*Dsound) := by ring
      _ ≤ (3*Y)*(5*Y) := mul_le_mul capA capD (by positivity) (by positivity)
      _ = 15*Y^2 := by ring
      _ ≤ P := mul_le_mul_of_nonneg_right (by linarith only [fixed27]) (sq_nonneg _)
  have Ppow : P ≤ P^dLow := calc
    P = P^(1:ℝ) := (Real.rpow_one P).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_two.trans P2)
      (by dsimp only [dLow]; exact_mod_cast (by omega : 1 ≤ max d₀ (max k₀ 1)+1))
  have flows : F*Real.exp 1 ≤ P^dLow :=
    ((mul_le_mul Fcap fixedExp (Real.exp_nonneg _) Y0).trans_eq (mul_comm _ _)).trans (fixedY.trans Ppow)
  have soundP : 1+Dsound+d⁻¹+(1-ν)⁻¹ ≤ P^dLow := by
    have cost : 1+Dsound+d⁻¹+(1-ν)⁻¹ ≤ 4*Y := by
      linarith only [D₀cap.trans P₀cap,d₀cap.trans P₀cap,νInv,Y1]
    exact cost.trans ((mul_le_mul_of_nonneg_right (by linarith only [fixed27] : (4:ℝ) ≤ fixed) Y0).trans
      (fixedY.trans Ppow))
  have timeP : 1+T+T⁻¹ ≤ P^dLow := by
    have tY := T₀.trans P₀cap
    exact (show 1+T+T⁻¹ ≤ 3*Y by linarith only [tY,timeInv,Y1]).trans
      ((mul_le_mul_of_nonneg_right (by linarith only [fixed27] : (3:ℝ) ≤ fixed) Y0).trans (fixedY.trans Ppow))
  have invP : P⁻¹ ≤ d := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hd) ((d₀cap.trans P₀cap).trans boundY)
  have upperP : Dsound ≤ P := (D₀cap.trans P₀cap).trans boundY
  obtain ⟨Γ,_,Γweak,_,Γrep,_⟩ := Seed.exists_closed_seed_residual_readouts hT P2 hc hv Pc Pv
    (fun t x => ⟨invP.trans ((le_add_of_nonneg_right he.le).trans (state t x).1),
      ((state t x).2.1.trans (sub_le_self _ he.le)).trans upperP⟩)
  have mass : ManuscriptNewtonTrialLowGeometry.massIntegral T c v+T*(H*δ) ≤ 3*η/2 := by
    apply (add_le_add massInt le_rfl).trans
    rwa [← mul_add]
  have rad := radial
  rw [show 3*ε/4=ε-ε/4 by ring] at rad
  exact @manuscriptNewtonTrialNeighborhood_of_prepared_profile
    T freq d Dsound ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ P K e (3*η/2) η Q (ε/4) F Bflow
    hT hf hd hD hν hν₁.le
    hi hk₀ κle ha ha' hR hTR P2 hG logP K0 (by positivity) (by linarith only [hη₈]) Q0
    (by positivity) (by linarith only [hε]) hQmax F1 Bflow0 bLin b 1 1 hLin hb
    c v hc hv Pv Γ flow.maps D base lifts rep space normP freqP (fixedFun.trans boundFix)
    invP upperP resP logRes le_rfl state δ1 δe mass curveTrial sign meas mono D0 cover rad
    (by simpa only [show ε/4/2 = ε/8 by ring] using radialTrial) (Γweak 2) Γrep flow.regularity flow.initial
    flow.smoothForward flow.smoothInverse flow.forward flow.inverse flow.spatialJets flow.displacement
    flow.second flowTrial flows soundP timeP
    (@radius c v hv firstOrder η δ (H*δ) le_rfl δ0 δ1 δMass)

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 42000000 in
theorem exists_preparedPacket_trialNeighborhood_of_sound_bounds
    {B Cinv κ₀ Qmax : ℝ} (hB : 1 ≤ B) (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {T freq G a P₀ ε C η Rprev Rmean d Dsound ν : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G → 0 < d → 0 ≤ Dsound → 0 ≤ ν → ν < 1 → 1 < a → a ≤ (3:ℝ)/2 →
      0 < ε → 0 ≤ C → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
    let Y := Real.exp (B*G)
    2 ≤ P₀ → T ≤ P₀ → d⁻¹ ≤ P₀ → Dsound ≤ P₀ → (1-ν)⁻¹ ≤ P₀ → C ≤ P₀ → Cinv ≤ P₀ → η⁻¹ ≤ P₀ → massEstimateConstant ≤ P₀ →
    Rprev ≤ P₀^276 → Rmean ≤ P₀^276 → P₀^276 ≤ Y →
    T⁻¹ ≤ Y → ε⁻¹ ≤ Y →
    1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Y →
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P₀^276 ∧
    ∀ {K e M Q F Bflow : ℝ}, 0 ≤ K → 0 < e → 0 ≤ Q → 1 ≤ F → 0 ≤ Bflow →
      K ≤ Y → e⁻¹ ≤ Y → F ≤ Y → Bflow ≤ Y →
      T*M ≤ η → Q*T^2/Real.pi^2 ≤ 1-3*η →
    let p := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le p b),
      (∀ q, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+q),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b q) u = base) →
      ‖base‖ ≤ Y →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
      ContDiff ℝ 2 c → ContDiff ℝ 2 v →
      ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      (∀ t : I, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
      (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      (∀ (t : I) x, let z : SpaceTime := (t,x)
        d+e ≤ c z ∧ c z ≤ Dsound-e ∧ ‖v z‖+(1+ν)*e ≤ ν*c z ∧
          ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧
          ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ K) →
      (∀ (t : I) x, ‖v (t,x)‖+1 ≤ P₀ ∧ ‖velocityJacobian v (t,x)‖+1 ≤ P₀ ∧
        |relativeMassResidual (fun y => (c y)⁻¹) v (t,x)|+1 ≤ P₀) →
      ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M →
      (∀ᵐ z ∂slabVolume T, ∀ q : Space,
        ⟪effectiveJacobiCurvature (fun y => (c y)⁻¹) v z q,q⟫ ≤ Q*‖q‖^2) →
    ∀ (D : ℝ → ℝ), Measurable D → AntitoneOn D (Ioi 0) → (∀ r, 0 ≤ D r) →
      (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ D ‖x‖) →
      (let σ := (volume : Measure ℝ).restrict (Ioi 0)
       eLpNorm D 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 σ ≤ ENNReal.ofReal (3*ε/4)) →
      PreparedPacketClosedFlow T v F Bflow →
      ManuscriptNewtonTrialNeighborhood hT.le p d Dsound ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro d₀ k₀ dLow
  let answer := exists_preparedPacket_trialNeighborhood_uniform_sound_bounds (Qmax := Qmax) hB hi hk₀ bLin b hLin hb
  let Bphys := answer.choose
  let γ := answer.choose_spec.choose
  have facts := answer.choose_spec.choose_spec
  refine Exists.intro Bphys (Exists.intro γ ⟨facts.1,facts.2.1,?_⟩)
  intro T freq G a P₀ ε C η Rprev Rmean d Dsound ν hT hf hG hLog hd hD hν hν₁ ha ha' hε hC hQmax hη hη₈ κle Y
    hP₀ T₀ d₀cap D₀cap ν₀cap C₀ inv₀ η₀ mass₀ prev mean Ppay timeInv εInv Wcap
  have P₀cap : P₀ ≤ Y := (le_self_pow₀ (one_le_two.trans hP₀) (by decide : (276:ℕ) ≠ 0)).trans Ppay
  exact facts.2.2 hT hf hG hLog hd hD hν hν₁ ha ha' hε hC hQmax hη hη₈ κle
    hP₀ T₀ d₀cap D₀cap C₀ inv₀ η₀ mass₀ prev mean Ppay timeInv εInv (ν₀cap.trans P₀cap) Wcap

end ChaplyginBlowup.Acoustic
