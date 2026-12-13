import ChaplyginBlowup.OuterSeedTrialLogarithmicBudget
import ChaplyginBlowup.OuterSeedClosedResidualReadouts
import ChaplyginBlowup.OuterSeedLowPhysicalCapsFromGraph
import ChaplyginBlowup.OuterSeedFiniteRadiusFromCompletedProfiles
import ChaplyginBlowup.OuterSeedWeightedTrialRadius
import ChaplyginBlowup.ManuscriptNewtonNeighborhoodFromPreparedProfile

/-! The actual seed graph, with its closed physical readouts, supplies a
single Newton neighborhood on the manuscript Mach-dependent radius. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 50000000 in
theorem exists_seed_trial_neighborhood_of_closed_base
    {Cinv κ₀ Qmax Rm a : ℝ}
    (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀) (hk : κ₀ ≤ 1/2)
    (hRm : 0 ≤ Rm) (ha : 1 < a) (ha' : a ≤ (3:ℝ)/2)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {ε C Av : ℝ}, 0 < ε → ε^(4/3:ℝ) ≤ Qmax → 0 ≤ C → 0 ≤ Av →
    ∃ Xmin : ℝ, 2 ≤ Xmin ∧
    ∀ {X μ T freq G : ℝ} (hT : 0 < T) (hf : 2 ≤ freq),
      Xmin ≤ X → X ≤ freq → 0 < μ → μ ≤ 1 → μ = freq^(-Rm) →
      1 ≤ T → T ≤ 6/μ → 1 ≤ G → Real.log freq ≤ G → 4/ε ≤ Real.exp G →
    let R := μ⁻¹*X^(9034:ℕ)
    let h₁ := one_le_two.trans hf
    let p := zero_lt_one.trans_le h₁
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le p b),
    (∀ n, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+n),
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n) u = base) →
    ‖base‖ ≤ Real.exp (2*G) →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    ContDiff ℝ 2 c → ContDiff ℝ 2 v →
    ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
    (∀ t : I, ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x))) →
    (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      conjugatingWeight a R x • soundPerturbation v c (t,x)) →
    (∀ (t : I) x, c (t,x) ∈ Icc (3/4:ℝ) (5/4) ∧ ‖v (t,x)‖ ≤ 1/4) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space),
      ‖v z‖ ≤ Av*μ ∧ ‖velocityJacobian v z‖ ≤ (Av*μ)*X^(3011:ℕ)) →
    ∀ {M Q₀ : ℝ}, 0 ≤ M → M ≤ 1 → 0 ≤ Q₀ →
    (∀ (t : I) x, |relativeMassResidual (fun z => (c z)⁻¹) v (t,x)| ≤ M) →
    ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M → T*M ≤ 1/8 →
    (∀ (t : I) (x q : Space), ⟪effectiveJacobiCurvature (fun z => (c z)⁻¹) v (t,x) q,q⟫_ℝ ≤ Q₀*‖q‖^2) →
    Q₀*T^2/Real.pi^2 ≤ 1/8 →
    ∀ (B : ℝ → ℝ), Measurable B → AntitoneOn B (Ioi 0) → (∀ s, 0 ≤ B s) →
    (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ B ‖x‖) →
    (let σ := (volume : Measure ℝ).restrict (Ioi 0)
     eLpNorm B 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 σ ≤ ENNReal.ofReal (ε/2)) →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (F Bflow : ℝ),
    let Y (z : SpaceTime) := Φ z.1 z.2
    ClosedSlabFlowRegularity T Y v → (∀ x, Y (0,x) = x) →
    (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
    (∀ t : I, eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal F) →
    (∀ t : I, eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal F) →
    (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2) S) →
    (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => Y (t,x)-x)) →
    (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (fun y => Y (t,y)) x‖ ≤ Bflow) →
    1 ≤ F → F ≤ freq^2 → 0 ≤ Bflow →
    Bflow ≤ T*(exists_scaledSoundTrial_commonPhysicalCaps.choose*(freq^6*‖base‖))*F^4 →
    ManuscriptNewtonTrialNeighborhood hT.le p (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro d₀ k₀ dLow
  let Cjet := exists_scaledSoundTrial_commonPhysicalCaps.choose
  let Cres := (exists_scaledSoundTrialResidualPair_of_lifts bLin b 1 (by omega) hb).choose
  let funCost (q : ℕ) := (2:ℝ)^(2*(q+2))*(2:ℝ)^(4*(q+3)^3)/angularFourierFactor
  let W := 1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ)
  let fixed := max (2+angularFourierFactor*(1+Cres))
    (max (Real.exp 1) (max Cjet (max W (max (funCost (bLin+4)) (funCost (bLin+2))))))
  have W₀ : 0 ≤ W := by
    have u : 0 ≤ a-1 := sub_nonneg.mpr ha.le
    have w : 0 ≤ 4*a-1 := by linarith only [ha]
    dsimp only [W]
    positivity
  have jet₀ : 0 ≤ Cjet := exists_scaledSoundTrial_commonPhysicalCaps.choose_spec.1.le
  have fx : Real.exp 1 ≤ fixed := (le_max_left _ _).trans (le_max_right _ _)
  have ff : 1 ≤ fixed := (Real.one_le_exp zero_le_one).trans fx
  have fjet : Cjet ≤ fixed := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have fW : W ≤ fixed := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have ffun : max (funCost (bLin+4)) (funCost (bLin+2)) ≤ fixed :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  let Bphys := 18*(Real.log (6+fixed)+2+9034*(1+Rm)+Rm)
  have log₀ : 0 ≤ Real.log (6+fixed) := Real.log_nonneg (by linarith only [ff])
  have B₀ : 0 ≤ Bphys := by dsimp only [Bphys]; positivity
  have cres : Real.log (2+angularFourierFactor*(1+Cres)) ≤ Bphys := by
    have ce : 0 < 2+angularFourierFactor*(1+Cres) := by
      have hCr : 0 < Cres := (exists_scaledSoundTrialResidualPair_of_lifts bLin b 1 (by omega) hb).choose_spec.1
      have hf := angularFourierFactor_pos
      positivity
    have bm := Real.log_le_log ce ((le_max_left _ _ : 2+angularFourierFactor*(1+Cres) ≤ fixed).trans
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6)))
    exact bm.trans (by dsimp only [Bphys]; nlinarith only [hRm,log₀])
  let scalar := exists_seed_trial_exponent_retaining_margins
    (η := 2) jet₀ (add_nonneg B₀ zero_le_one) (by norm_num)
  let γ := scalar.choose
  have scalarSpec := scalar.choose_spec
  refine ⟨Bphys,γ,B₀,scalarSpec.1,?_⟩
  intro ε C Av hε hQmax hC hAv
  let rad := exists_seed_weighted_trial_radius_at_mach
    (d := 1/2) (D := 2) (κmin := 1/2) (by norm_num) (by norm_num) hC
    (zero_le_one.trans hi) (by norm_num) hAv 3011
  let Xmin := rad.choose
  have baseLimits := rad.choose_spec
  refine ⟨Xmin,baseLimits.1,?_⟩
  intro X μ T freq G hT hf hX xfreq hμ hμ₁ hMach t1 tmax g1 gLog largeG R h₁ p I S Z
    base lifts bNorm c v hc hv Pc Pv spatial rep state vel M Q₀ m0 m1 q0 hGamma mInt mSmall hCurve hQ
    B hB hmB hpB hRad hBR Φ F Bflow Y flow start fwd inv hF hInv fj self h₂ F1 Fbound bf0 bf'
  have x1 := one_le_two.trans (baseLimits.1.trans hX)
  have ha₀ : 0 ≤ a := zero_le_one.trans ha.le
  have radius := @baseLimits.2 X μ T a hX hμ hμ₁ hT.le tmax ha ha'
  have cover := radius.1
  have R1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _ |>.trans cover)
  have TR : T ≤ R := (le_max_right _ _).trans (le_max_left _ _ |>.trans cover)
  have rmax := finite_seed_weight_radius_at_mach x1 xfreq hRm hMach
  let K := Cjet*(freq^6*‖base‖)+M
  obtain ⟨P,p2,pfix,pfreq,pLog,pExp,pNorm,pMax,pFlow,pSound,pTime,pRes⟩ :=
    seed_trial_logarithmic_budget hRm hf g1 gLog hMach t1 tmax rmax
      (zero_le_one.trans ff) jet₀ fjet (zero_le_one.trans F1) Fbound bf'
      (norm_nonneg _) bNorm scalarSpec.1.le m0 m1 fW fx
  have physical0 : 0 ≤ Cjet*(freq^6*‖base‖) :=
    mul_nonneg jet₀ (mul_nonneg (pow_nonneg (zero_le_one.trans h₁) 6) (norm_nonneg _))
  have K0 : 0 ≤ K := add_nonneg physical0 m0
  let W' := (4/ε)*W
  have W'₀ : 0 ≤ W' := mul_nonneg (div_nonneg (by norm_num) hε.le) W₀
  have pW : W ≤ P := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans pMax)))))
  have payW : W' ≤ Real.exp ((Bphys+1)*G) := calc
    _ ≤ Real.exp G*Real.exp (Bphys*G) := mul_le_mul largeG (pW.trans pExp) W₀ (Real.exp_nonneg _)
    _ = Real.exp (Bphys*G)*Real.exp G := mul_comm _ _
    _ = _ := by rw [add_mul,one_mul,Real.exp_add]
  have extend : P ≤ Real.exp ((Bphys+1)*G) := pExp.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans g1)))
  have payAll : max μ⁻¹ (max T (max K (max F (max Bflow (max R W'))))) ≤ Real.exp ((Bphys+1)*G) := by
    have upper := pMax.trans extend
    simp only [max_le_iff] at upper ⊢
    exact ⟨upper.1,upper.2.1,upper.2.2.1,upper.2.2.2.1,upper.2.2.2.2.1,upper.2.2.2.2.2.1,payW⟩
  obtain ⟨δ0,δe,δμ,mδ,qδ,rδ',fδ⟩ := @scalarSpec.2 freq G γ μ T K F Bflow R W' M Q₀
    h₁ g1 gLog le_rfl hμ hT.le K0 (zero_le_one.trans F1) bf0 (zero_le_one.trans R1) W'₀
    payAll mSmall hQ
  let δ := Cjet*(freq^6*Real.exp (-γ*G))
  let H := 3+(1+2+K)/(1/2:ℝ)+K*(1+2)/(1/2:ℝ)^2
  have rδ : ((2+H)*δ)*(R*W) ≤ (ε/2)/2 := by
    have rearrange (x y z q : ℝ) : (x*(y*z))*q = x*(y*(q*z)) := by ring
    have smallRad : (((2+H)*δ)*(R*W))* (4/ε) ≤ 1 := by
      rw [rearrange]
      exact rδ'.trans_eq (by norm_num)
    have upper := mul_le_mul_of_nonneg_right smallRad (div_nonneg hε.le (by norm_num : (0:ℝ) ≤ 4))
    have pay : (4/ε)*(ε/4) = 1 := by field_simp [hε.ne']
    rw [mul_assoc,pay,mul_one,one_mul] at upper
    exact upper.trans_eq (by ring)
  have δ1 : δ ≤ 1 := δe.trans (by norm_num)
  have ℓ (t : I) (x : Space) : c (t,x) ∈ Icc (2:ℝ)⁻¹ 2 := by
    obtain ⟨h,_⟩ := state t x
    exact ⟨(by norm_num : (2:ℝ)⁻¹ ≤ 3/4).trans h.1,h.2.trans (by norm_num)⟩
  obtain ⟨Γ,_,wΓ,_,repΓ,_⟩ := exists_closed_seed_residual_readouts hT le_rfl hc hv Pc Pv ℓ
  obtain ⟨caps,_⟩ := seed_low_physical_caps_of_weighted_graph hT h₁ ha₀ ha' R1 (by omega)
    base lifts c v hc hv spatial rep
  have hKcap : Cjet*(freq^6*‖base‖) ≤ K := le_add_of_nonneg_right m0
  have onBase (t : I) (x : Space) : let z : SpaceTime := (t,x)
      (1/2:ℝ)+1/16 ≤ c z ∧ c z ≤ 2-1/16 ∧ ‖v z‖+(1+(1/2:ℝ))*(1/16) ≤ (1/2:ℝ)*c z ∧
        ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧
        ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ K := by
    obtain ⟨range,vs⟩ := state t x
    obtain ⟨_,_,dc,dv,dj⟩ := caps t x
    exact ⟨(by norm_num : (1/2:ℝ)+1/16 ≤ 3/4).trans range.1,
      range.2.trans (by norm_num),by linarith only [range.1,vs],
      dc.trans hKcap,dv.trans hKcap,dj.trans hKcap,(hGamma t x).trans
        (le_add_of_nonneg_left physical0)⟩
  have mBounds : ManuscriptNewtonTrialLowGeometry.massIntegral T c v+T*(H*δ) ≤ 1/4 := calc
    _ ≤ T*M+T*(H*δ) := add_le_add mInt le_rfl
    _ = T*(M+H*δ) := (mul_add _ _ _).symm
    _ ≤ _ := mδ
  have κBounds : ∀ᵐ z ∂slabVolume T, ∀ q : Space,
      ⟪effectiveJacobiCurvature (fun u => (c u)⁻¹) v z q,q⟫_ℝ ≤ Q₀*‖q‖^2 :=
    ae_slab_of_forall_interior (fun z hz => hCurve ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2)
  have Pmono : P ≤ P^dLow := calc
    _ = P^(1:ℝ) := (Real.rpow_one P).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_two.trans p2)
      (by dsimp only [dLow]; exact_mod_cast (by omega : 1 ≤ max d₀ (max k₀ 1)+1))
  have pInv : P⁻¹ ≤ 1/2 := (inv_anti₀ (by norm_num : (0:ℝ) < 2) p2).trans_eq (by norm_num)
  have H₀ : 0 ≤ H := by dsimp only [H]; positivity
  have sharp := @radius.2 c v hv vel (1/2) M H δ le_rfl m0 H₀ δ0 δμ
    (fun z hz => hGamma ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2)
    (mδ.trans (by linarith only [hAv]))
  exact @manuscriptNewtonTrialNeighborhood_of_prepared_profile
    T freq (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G a R γ P K (1/16) (1/4) (1/2) Q₀ (ε/2) F Bflow
    hT h₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hi hk₀ hk ha ha' R1 TR p2 g1 pLog K0 (by norm_num) (by norm_num) q0
    (half_pos hε).le (by linarith only [hε]) hQmax F1 bf0 bLin b 1 1 hLin hb
    c v hc hv Pv Γ Φ B base lifts rep spatial (by simpa only [pow_one] using pNorm)
    pfreq (ffun.trans pfix) pInv p2 (by simpa only [pow_one] using pRes δ δ1) cres le_rfl
    onBase δ1 δe mBounds qδ κBounds hB hmB hpB hRad
    (hBR.trans (ENNReal.ofReal_le_ofReal (by linarith only []))) rδ
    (wΓ 2) repΓ flow start fwd inv hF hInv fj self h₂ fδ
    (pFlow.trans Pmono) (by norm_num; exact pSound.trans Pmono) (pTime.trans Pmono) sharp

end ChaplyginBlowup.Seed
