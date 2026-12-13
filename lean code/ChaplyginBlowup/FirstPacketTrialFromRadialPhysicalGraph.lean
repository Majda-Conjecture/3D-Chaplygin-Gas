import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphFlowData
import ChaplyginBlowup.FirstPacketTrialCurvatureWithClosedMassIntegral

/-! Assemble the Newton neighborhood on the same physical graph and its actual
flow. The curvature, normalized residual and scalar clock and radius bounds
are inputs to this conditional theorem. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 36000000 in
theorem exists_first_packet_trial_from_radial_physical_graph
    {Cinv κ₀ Qmax : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let B := 16+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant)
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {T μ X z Ch P₀ ε C η Rprev Rmean : ℝ},
    let freq := outerLayerFrequency z 0
    let G := 1+Real.log freq
    let Y := Real.exp (B*G)
    ∀ (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ Ch → 0 < ε → 0 ≤ C → ε^(4/3:ℝ) ≤ Qmax →
      0 < η → η < 1/8 → κ₀ ≤ η →
      2 ≤ P₀ → T ≤ P₀ → C ≤ P₀ → Cinv ≤ P₀ → η⁻¹ ≤ P₀ → Helmholtz.massEstimateConstant ≤ P₀ →
      Rprev ≤ P₀^276 → Rmean ≤ P₀^276 → P₀^276 ≤ Real.exp (z^(3/2:ℝ)/4) →
      T⁻¹ ≤ Y → ε⁻¹ ≤ Y →
      1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Y →
    ∃ (R : ℝ) (hR : 1 ≤ R), max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P₀^276 ∧
    ∀ (N : ℕ), 6 ≤ N → ∀ (U : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (Q : SoundProfile),
      PreparedPacketPhysicalNewtonGraphFlowData (G := G) hT hf
        (by norm_num : 0 ≤ (5:ℝ)/4) hR b (by omega) N φ U Q →
      FirstPacketTrialCurvatureAndResidual T μ X z Ch η U φ Q →
    let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ φ slab →
      (∀ w ∈ slab, (1/2:ℝ)+1/16 ≤ (U w).snd ∧ (U w).snd ≤ 2-1/16 ∧
        ‖(U w).fst‖+(1+(1/2:ℝ))*(1/16) ≤ (1/2:ℝ)*(U w).snd) →
      (∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ U) slab →
        ∀ w ∈ slab, ‖v w‖+1 ≤ P₀ ∧ ‖velocityJacobian v w‖+1 ≤ P₀) →
      (∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiff ℝ 2 c → ContDiff ℝ 2 v →
        EqOn (fun w => (v w,c w)) U slab →
        ∃ D : ℝ → ℝ, Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ r, 0 ≤ D r) ∧
          (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ D ‖x‖) ∧
          eLpNorm D 1 (volume.restrict (Ioi 0))+
            (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (3*ε/4)) →
    let p := zero_lt_one.trans_le hf
    let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
    let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
    let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    let Aop := weightedSoundRestLinear hT.le p b (5/4) (zero_lt_one.trans_le hR)
    let Bop := weightedSoundBilinear hT.le p (by norm_num : 0 ≤ (5:ℝ)/4)
      (zero_lt_one.trans_le hR) b (by omega)
    ∃ base : ScaledSoundCorrectionSpace hT.le p b,
      (∀ t : Icc (0:ℝ) T, (trace base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight (5/4) R x • (soundFibreEquiv (U (t,x))-soundRest)) ∧
      carlemanOrderNorm G freq lower base ≠ ⊤ ∧
      carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*
        carlemanOrderNorm G freq readout (angularFourierFactor • (Aop base+Bop base base)) ≤
          ENNReal.ofReal (Real.exp (2*G)) ∧
      ManuscriptNewtonTrialNeighborhood hT.le p (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G
        (5/4) R γ bLin b base := by
  intro B d₀ k₀ dLow
  have logDer : 0 ≤ Real.log (max 1 preparedPacketClosedGraphDerivativeConstant) :=
    Real.log_nonneg (le_max_left _ _)
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [logDer]
  let constants := exists_preparedPacket_trialNeighborhood_with_existing_radii
    (Qmax := Qmax) hB hi hk₀ bLin b hLin hb
  have facts := constants.choose_spec.choose_spec
  refine Exists.intro constants.choose (Exists.intro constants.choose_spec.choose ⟨facts.1,facts.2.1,?_⟩)
  intro T μ X z Ch P₀ ε C η Rprev Rmean freq G Y hT hf hCh hε hC hQmax hη hη₈ hκ
    hP₀ timeCap constantCap inverseCap etaCap massCap prevRadius meanRadius paid invTime invEpsilon weightCap
  have hG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hf)
  have hLog : Real.log freq ≤ G := le_add_of_nonneg_left zero_le_one
  have hGB : G ≤ B*G := le_mul_of_one_le_left (zero_le_one.trans hG) hB
  have freqPrice : freq ≤ Y :=
    (Real.exp_log (zero_lt_one.trans_le hf)).symm.le.trans (Real.exp_le_exp.mpr (hLog.trans hGB))
  have quarter : Real.exp (z^(3/2:ℝ)/4) ≤ Y := by
    have logFreq : Real.log freq = z^(3/2:ℝ) := Real.log_exp _
    rw [← logFreq]
    exact Real.exp_le_exp.mpr ((by linarith only [Real.log_nonneg hf] :
      Real.log freq/4 ≤ Real.log freq).trans (hLog.trans hGB))
  let radius := facts.2.2 hT hf hG hLog
    (by norm_num : (1:ℝ)<5/4) (by norm_num) hε hC hQmax hη hη₈ hκ
    hP₀ timeCap constantCap inverseCap etaCap massCap prevRadius meanRadius (paid.trans quarter)
    invTime invEpsilon weightCap
  let R : ℝ := radius.choose
  have lowerR : max (max Rprev Rmean) (max T 1) ≤ R := radius.choose_spec.1
  have hR : 1 ≤ R := (le_max_right T 1).trans ((le_max_right _ _).trans lowerR)
  refine ⟨R,hR,lowerR,radius.choose_spec.2.1,?_⟩
  intro N hN U φ Q graph prepared slab hφ state low radial p lower readout trace Aop Bop
  rcases graph with ⟨L,Ader,_hL,hLf,_hAG,states,sources,v,c,stateTrace,_sourceTrace,_orders,
    compatible,baseBound,finite,joint,hv,hc,agree,smooth,⟨Pc⟩,⟨Pv⟩,traceBase,hQ,residual,
    derivs,_jac,F,Bflow,hF,hBflow,Fprice,flowPrice,⟨actualFlow⟩⟩
  refine ⟨states 0,stateTrace 0,finite,joint,?_⟩
  have ownState (w : SpaceTime) (hw : w ∈ slab) :
      (1/2:ℝ)+1/16 ≤ c w ∧ c w ≤ 2-1/16 ∧ ‖v w‖+(1+(1/2:ℝ))*(1/16) ≤ (1/2:ℝ)*c w := by
    simpa only [← agree hw] using state w hw
  have ownVelocity := low v hv (fun _ hw => congrArg Prod.fst (agree hw))
  have budgets := prepared.of_physical_representatives hT hCh hη hη₈ hP₀ paid N hN v c hc hv agree
    (fun w hw => ⟨(le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/16)).trans (ownState w hw).1,
      (ownState w hw).2.1.trans (sub_le_self _ (by norm_num))⟩)
    hφ hQ residual (fun t x => (ownVelocity (t,x) ⟨t.property,mem_univ x⟩).2)
  rcases budgets with ⟨M,Keff,_hM,hM₁,hKeff,massTime,mass,integral,sign,curvatureTime,_margin,_poincare⟩
  have envelope := radial c v hc hv agree
  rcases envelope with ⟨D,meas,mono,nonneg,cover,budget⟩
  let K := max 1 (preparedPacketClosedGraphDerivativeConstant*(freq^6*‖states 0‖))
  have price {d : ℝ} (hd : d ≤ 16) :
      Real.exp ((d+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant))*G) ≤ Y :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add hd (le_refl (Real.log (max 1 preparedPacketClosedGraphDerivativeConstant))))
      (zero_le_one.trans hG))
  have derivativeCap : K ≤ Y :=
    (preparedPacket_closedGraphDerivativeCap_le_exp hf hG hLog (baseBound.trans hLf)).trans (price (by norm_num))
  have sixteenth : (16:ℝ) ≤ Y :=
    (show (16:ℝ) ≤ B from le_add_of_nonneg_right logDer).trans
      ((le_mul_of_one_le_right (zero_le_one.trans hB) hG).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact radius.choose_spec.2.2 (K := K) (e := 1/16) (M := M) (Q := Keff) (F := F) (Bflow := Bflow)
    (zero_le_one.trans (le_max_left _ _)) (by norm_num) hKeff hF hBflow derivativeCap
    ((show (1/16:ℝ)⁻¹ = 16 by norm_num).le.trans sixteenth)
    (Fprice.trans (price (by norm_num))) (flowPrice.trans (price (by norm_num))) massTime curvatureTime
    (states 0) (fun n => ⟨states n,(compatible n).1⟩) (baseBound.trans (hLf.trans freqPrice))
    c v hc hv Pc Pv (fun t => energyPairMap.contDiff.comp (((smooth t).2.sub contDiff_const).prodMk (smooth t).1))
    traceBase
    (fun t x => let hw : ((t:ℝ),x) ∈ slab := ⟨t.property,mem_univ x⟩
      ⟨(ownState (t,x) hw).1,(ownState (t,x) hw).2.1,(ownState (t,x) hw).2.2,
       (derivs t x).1.trans (le_max_right _ _),(derivs t x).2.1.trans (le_max_right _ _),
       (derivs t x).2.2.trans (le_max_right _ _),(mass t x).1.trans (hM₁.trans (le_max_left _ _))⟩)
    (fun t x => let hw : ((t:ℝ),x) ∈ slab := ⟨t.property,mem_univ x⟩
      ⟨(ownVelocity (t,x) hw).1,(ownVelocity (t,x) hw).2,(mass t x).2⟩)
    integral sign D meas mono nonneg cover budget actualFlow

end ChaplyginBlowup.Seed
