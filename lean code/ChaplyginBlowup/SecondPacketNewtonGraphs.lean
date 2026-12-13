import ChaplyginBlowup.SecondPacketCompletedPrefixCorrectionInputs
import ChaplyginBlowup.SecondPacketScheduledGraphGates
import ChaplyginBlowup.ScheduledPacketPhysicalNewtonGraphs
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCaps

/-! The actual second finite sum and its own normalized residual give the
Newton graphs at the scheduled frequency and a common physical radius. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 16700 in
set_option maxHeartbeats 33000000 in
theorem eventually_second_packet_physical_newton_graphs_and_residual_caps (b : ℕ) (hb : 6 ≤ b)
    (N : ℕ) (hN : 2 ≤ N) (Cnext Ecap : ℝ) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ U Rold Bflow seedTime absolute budget ζ Rmean Rcorr Ucost Ugrad Peak : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → 1 ≤ Rmean → Rmean ≤ Rcorr →
      ∀ (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext),
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {K : Set Space} {amp : I → ℝ} {leading : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K old φ amp leading),
      1 ≤ Ugrad → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      let freq := outerLayerFrequency z 1
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      ScheduledPacketPhysicalNewtonGraphs hT freq Rcorr b hb N old φ V := by
  obtain ⟨C,hC,arrays⟩ := exists_second_packet_prefix_correction_coefficients
  let D := 1+C*(1+Cnext)
  filter_upwards [eventually_ge_atTop (max 1 (4*max Ecap D)),
    eventually_second_packet_graph_gates_from_common_cost b N (max Ecap D) (hEcap.trans (le_max_left _ _))]
    with z hzCost gates
  have hz : 1 ≤ z := (le_max_left _ _).trans hzCost
  intro μ U Rold Bflow seedTime absolute budget ζ Rmean Rcorr Ucost Ugrad Peak activationTime child Φ Ψ
    hμ hRmean radius window center T hT I X Y m₀ normal φ same coeff old K amp leading P
    hUgrad hCostGrad hCost peakCap amplitude common freq V
  unfold ScheduledPacketPhysicalNewtonGraphs
  intro _I S G Z residual
  obtain ⟨H,A,r,P',hH,hA,hr,charge,meanEq,oscEq,_,_,common',oldSmooth,phaseSmooth,normalSmooth,
    timeSmooth,phaseDer,timeDer,exactResidual,_,normalJet,timeJet,parentJet,oldWord,normalWord⟩ :=
    arrays hμ hRmean window center same coeff P common
  let Γ := Cnext*(outerFastScale z 2)^(7/16:ℝ)
  have fast : (outerFastScale z 2)^(7/16:ℝ) = z^(7/4:ℝ) := by
    change ((z^2)^2)^(7/16:ℝ) = _
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hz)]
    norm_num
  have next : Γ ≤ Cnext*z^2 := by
    unfold Γ
    rw [fast]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (7:ℝ)/4 ≤ 2)) hNext
  have zSq : 1 ≤ z^2 := one_le_pow₀ hz
  have measured : 1+C*(1+Γ) ≤ D*z^2 := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (add_le_add zSq next) hC.le,zSq]
  let paid := max Ucost (1+C*(1+Γ))
  have paid₁ : 1 ≤ paid := hUgrad.trans (hCostGrad.trans (le_max_left _ _))
  have H₀ := zero_le_one.trans hH
  have logH := Real.log_nonneg hH
  have logr := Real.log_nonneg hr
  have logPay : Real.log H ≤ paid :=
    (show Real.log H ≤ 1+C*(1+Γ) by linarith only [charge,hA,logr]).trans (le_max_right _ _)
  have HPaid : H ≤ Real.exp paid := (Real.exp_log (zero_lt_one.trans_le hH)).ge.trans (Real.exp_le_exp.mpr logPay)
  have priceR : max Ucost (Real.log r) ≤ paid := max_le (le_max_left _ _)
    ((show Real.log r ≤ 1+C*(1+Γ) by linarith only [charge,hA,logH]).trans (le_max_right _ _))
  have priceA : max Ugrad (1+A) ≤ paid := max_le (hCostGrad.trans (le_max_left _ _))
    ((show 1+A ≤ 1+C*(1+Γ) by linarith only [charge,logH,logr]).trans (le_max_right _ _))
  have fit : paid ≤ max Ecap D*z^2 := max_le
    (hCost.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg z)))
    (measured.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg z)))
  have hPeak := (amplitude ⟨0,le_rfl,hT.le⟩).1.le.trans (amplitude _).2
  obtain ⟨hf,hG,hY,hPow,hL,hAder,_,hMass,massPay,hMom,momPay⟩ := gates P' paid₁ le_rfl fit hPeak
    (peakCap.trans (Real.exp_le_exp.mpr (le_max_left _ _))) (common'.mono priceR priceA) H₀ HPaid
  have openGradient : EqOn normal (spatialGradient φ) (Ioo 0 T ×ˢ (univ : Set Space)) := by
    intro w hw
    have inside : Ioo 0 T ×ˢ (univ : Set Space) ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
    have near : S ∈ 𝓝 w := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw) inside
    have hg : HasGradientAt (fun y => φ (w.1,y)) (normal w) w.2 :=
      hasGradientAt_iff_hasFDerivAt.mpr (phaseDer ⟨w.1,(inside hw).1⟩ w.2)
    rw [spatialGradient_slice ((phaseSmooth.contDiffAt near).differentiableAt (by simp)),hg.gradient]
  have hRcorr := hRmean.trans radius
  have graph := P'.exists_physicalNewtonGraphs_of_completedPrefix hT hN hf (by norm_num) (by norm_num)
    (zero_lt_one.trans_le hRmean) hRcorr radius hPeak amplitude b hb
    (fun w => -⟪normal w,coeff.V w⟫_ℝ) (fun _ => H) (fun _ => H) (fun _ => H) (fun _ => H)
    hG (le_add_of_nonneg_left zero_le_one) hL hAder oldSmooth phaseSmooth normalSmooth timeSmooth
    openGradient phaseDer timeDer exactResidual (fun _ => H₀) (fun _ => H₀)
    (fun _ _ => H₀) (fun _ _ => H₀) oldWord normalWord normalJet timeJet parentJet
  refine ⟨hf,hRcorr,?_,?_⟩
  · refine ⟨_,_,graph.1,hL,hAder,?_⟩
    simpa only [meanEq,oscEq] using graph.2
  · have quarter : Real.exp paid ≤ Real.exp (Real.log freq/4) := by
      apply Real.exp_le_exp.mpr
      rw [log_second_packet_frequency_eq (zero_le_one.trans hz)]
      have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hzCost) (sq_nonneg z)
      linarith only [h,fit]
    have phase := preparedPacket_phaseDerivative_le_of_totalJets (φ := φ) (normal := normal) phaseDer normalJet
    obtain ⟨_,_,mass,mom⟩ := P'.closedPhaseGraph_newtonResidualCaps hT hN hf hPeak amplitude
      (fun _ => H) (fun _ => H) (fun _ => H) oldSmooth phaseSmooth normalSmooth openGradient exactResidual
      (fun _ _ => ⟨H₀,H₀⟩) (fun _ _ => H₀) oldWord normalWord parentJet
    refine ⟨H,_,_,hY,hPow,H₀,HPaid.trans quarter,hMass,massPay,hMom,momPay,phase,?_,?_⟩
    · simpa only [residual,V,meanEq,oscEq] using mass
    · simpa only [residual,V,meanEq,oscEq] using mom

set_option maxRecDepth 16700 in
set_option maxHeartbeats 33000000 in
theorem eventually_second_packet_physical_newton_graphs (b : ℕ) (hb : 6 ≤ b)
    (N : ℕ) (hN : 2 ≤ N) (Cnext Ecap : ℝ) (hNext : 0 ≤ Cnext) (hEcap : 0 ≤ Ecap) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ U Rold Bflow seedTime absolute budget ζ Rmean Rcorr Ucost Ugrad Peak : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
      (hμ : 0 < μ) → 1 ≤ Rmean → Rmean ≤ Rcorr →
      ∀ (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext),
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)),
      let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
      ∀ {K : Set Space} {amp : I → ℝ} {leading : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K old φ amp leading),
      1 ≤ Ugrad → Ugrad ≤ Ucost → Ucost ≤ Ecap*z^2 → Peak ≤ Real.exp Ucost →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → P.CommonCostBound Ucost Ugrad →
      let freq := outerLayerFrequency z 1
      let G := 1+Real.log freq
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      let residual := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
      ∃ (hf : 1 ≤ freq) (hRcorr : 1 ≤ Rcorr),
        PreparedPacketPhysicalNewtonGraphData (G := G) hT hf (by norm_num : 0 ≤ (5:ℝ)/4)
          hRcorr b hb N φ Z residual := by
  filter_upwards [eventually_second_packet_physical_newton_graphs_and_residual_caps b hb N hN Cnext Ecap hNext hEcap]
    with z graphs
  intro μ U Rold Bflow seedTime absolute budget ζ Rmean Rcorr Ucost Ugrad Peak activationTime child Φ Ψ
    hμ hRmean radius window center T hT I S X Y m₀ normal φ same coeff old K amp leading P
    hUgrad hOrder hUcost peakCap amplitude common freq G V Z residual
  obtain ⟨hf,hR,data,_⟩ := graphs hμ hRmean radius window center same coeff P
    hUgrad hOrder hUcost peakCap amplitude common
  exact ⟨hf,hR,data⟩

end ChaplyginBlowup.Seed
