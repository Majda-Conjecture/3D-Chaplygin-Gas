import ChaplyginBlowup.PreparedPacketClosedPhaseBackground
import ChaplyginBlowup.PreparedPacketLiftedFirstOrder

/-! Assemble the general Newton neighborhood after reading the approximate
velocity, sound speed, residual and full flow from a single phase sum. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Sobolev TimeSobolev Variational Helmholtz Newton Seed

/-- Data of the parent flow and the fixed first-order estimates for the
same profiles used in the Newton graph. -/
structure PreparedPacketPhaseFlowData (T freq : ℝ) (N : ℕ)
    (v₀ : SpaceTime → Space) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) where
  maps : ℝ → Space ≃ₜ Space
  l : Space →L[ℝ] ℝ
  m : SpaceTime → Space
  J : ℝ≥0
  Q : ℝ≥0
  C₁ : ℝ≥0
  C₃ : ℝ≥0
  labelNorm : ‖l‖ ≤ 1
  regularity : ClosedSlabFlowRegularity T (fun z => maps z.1 z.2) v₀
  initial : ∀ x, maps 0 x = x
  differentiableForward : ∀ t ∈ Icc 0 T, Differentiable ℝ (maps t : Space → Space)
  phase : ∀ t ∈ Icc 0 T, ∀ y, φ (t,maps t y) = l y
  phaseDerivative : ∀ t ∈ Icc 0 T, ∀ y,
    HasFDerivAt (fun x => φ (t,x)) (innerSL ℝ (m (t,y))) y
  transverse : ∀ t ∈ Icc 0 T, ∀ x θ, inner ℝ (m (t,x)) (V 1 ((t,x),θ)).fst = 0
  distortion : ∀ t ∈ Icc 0 T,
    LipschitzWith J (maps t : Space → Space) ∧ LipschitzWith J ((maps t).symm : Space → Space)
  inverseBound : ∀ t ∈ Icc 0 T, ∀ x, ‖inverseFlowJacobian (fun z => maps z.1 z.2) (t,x)‖ ≤ J
  inverseLipschitz : ∀ t ∈ Icc 0 T,
    LipschitzWith Q (fun x => inverseFlowJacobian (fun z => maps z.1 z.2) (t,x))
  profileBound :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ∀ j ∈ Finset.Icc 1 N, ∀ z ∈ Ω,
      let C := if j ≤ 2 then C₁ else C₃
      ‖V j z‖ ≤ C ∧ ‖fderivWithin ℝ (V j) Ω z‖ ≤ C
  frequency :
    let D := Q+J*max 1 J
    T*(2*((D*C₁:ℝ≥0):ℝ)+((Finset.Icc 3 N).card:ℝ)*((D*C₃:ℝ≥0):ℝ)) ≤ freq

/-- The independent physical margins to be checked on the closed
representatives of the full packet. Flow distortion is derived separately
from its parent flow and fixed-order profile estimates. -/
structure PreparedPacketNewtonMargins
    (T P₀ ε η Y Gcap : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space) where
  K : ℝ
  e : ℝ
  M : ℝ
  Q : ℝ
  D : ℝ → ℝ
  speed : ℝ≥0
  jacobian : ℝ≥0
  jacobianLipschitz : ℝ≥0
  K0 : 0 ≤ K
  e0 : 0 < e
  Q0 : 0 ≤ Q
  Kcap : K ≤ Y
  eCap : e⁻¹ ≤ Y
  timeMass : T*M ≤ η
  timeCurvature : Q*T^2/Real.pi^2 ≤ 1-3*η
  state : ∀ (t : Icc (0:ℝ) T) x, let z : SpaceTime := (t,x)
    (1/2:ℝ)+e ≤ c z ∧ c z ≤ 2-e ∧ ‖v z‖+(1+(1/2:ℝ))*e ≤ (1/2:ℝ)*c z ∧
      ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧
      ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K ∧ |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ K
  firstOrder : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖+1 ≤ P₀ ∧ ‖velocityJacobian v (t,x)‖+1 ≤ P₀ ∧
    |relativeMassResidual (fun y => (c y)⁻¹) v (t,x)|+1 ≤ P₀
  massIntegral : ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M
  signedCurvature : ∀ᵐ z ∂slabVolume T, ∀ q : Space,
    ⟪effectiveJacobiCurvature (fun y => (c y)⁻¹) v z q,q⟫ ≤ Q*‖q‖^2
  measurableEnvelope : Measurable D
  decreasingEnvelope : AntitoneOn D (Ioi 0)
  nonnegativeEnvelope : ∀ r, 0 ≤ D r
  radialCover : ∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ D ‖x‖
  radialBudget :
    let σ := (volume : Measure ℝ).restrict (Ioi 0)
    eLpNorm D 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 σ ≤ ENNReal.ofReal (3*ε/4)
  velocityCaps : ∀ t ∈ Icc 0 T, ∀ x, ‖v (t,x)‖ ≤ speed ∧ ‖velocityJacobian v (t,x)‖ ≤ jacobian
  jacobianBound : ∀ t ∈ Icc 0 T, LipschitzWith jacobianLipschitz (fun x => velocityJacobian v (t,x))
  secondFlowCap : T*(jacobianLipschitz:ℝ)*Gcap^4 ≤ Y

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 25000000 in
/-- Choose the physical exponent and the correction weight first. Then the
graph of the full finite sum determines both the representatives used for
the residual and the velocity of the full flow. -/
theorem exists_preparedPacket_trialNeighborhood_of_closed_phase_sum_with_existing_radii
    {B Cinv κ₀ Qmax : ℝ} (hB : 1 ≤ B) (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {T freq G a P₀ ε C η Rprev Rmean : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G → 1 < a → a ≤ (3:ℝ)/2 →
      0 < ε → 0 ≤ C → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
    let Y := Real.exp (B*G)
    2 ≤ P₀ → T ≤ P₀ → C ≤ P₀ → Cinv ≤ P₀ → η⁻¹ ≤ P₀ → massEstimateConstant ≤ P₀ →
    Rprev ≤ P₀^276 → Rmean ≤ P₀^276 → P₀^276 ≤ Y →
    T⁻¹ ≤ Y → ε⁻¹ ≤ Y →
    1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Y →
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P₀^276 ∧
    let hp := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hp 2 (Nat.le_add_right b m)
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le hp b),
      carlemanOrderNorm G freq P base ≠ ⊤ → ‖base‖ ≤ Y →
    ∀ {p Tparent : ℝ} {N : ℕ} {u : Flow}, 2 ≤ N → T ≤ Tparent →
    ∀ (_ : SolvesOn u Tparent) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile),
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let remainder := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ φ S →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ k < N, EqOn (soundProfileCoefficient N k W φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) →
    ∀ flow : PreparedPacketPhaseFlowData T freq N (fun z => (W z).fst) φ V,
    let D := flow.Q+flow.J*max 1 flow.J
    let A := T*(2*((D*flow.C₁:ℝ≥0):ℝ)+((Finset.Icc 3 N).card:ℝ)*((D*flow.C₃:ℝ≥0):ℝ))
    let Kmax := max 1 ((flow.J:ℝ)*(1+A*Real.exp 1))
    Kmax ≤ Y →
    (∀ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v → ContDiff ℝ 2 c → EqOn (fun z => (v z,c z)) U S →
      ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • remainder (phaseGraph freq φ z)) S →
      Nonempty (PreparedPacketNewtonMargins T P₀ ε η Y Kmax c v)) →
    ManuscriptNewtonTrialNeighborhood hT.le hp (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro d₀ k₀ dLow
  let answer := exists_preparedPacket_trialNeighborhood_with_existing_radii
    (Qmax := Qmax) hB hi hk₀ bLin b hLin hb
  let Bphys := answer.choose
  let γ := answer.choose_spec.choose
  have facts := answer.choose_spec.choose_spec
  let select := @facts.2.2
  refine Exists.intro Bphys (Exists.intro γ ⟨facts.1,facts.2.1,?_⟩)
  intro T freq G a P₀ ε C η Rprev Rmean hT hf hG hLog ha ha' hε hC hQmax hη hη₈ κle Y
    hP₀ T₀ C₀ inv₀ η₀ mass₀ prev mean Ppay timeInv εInv Wcap
  let radius := select hT hf hG hLog ha ha' hε hC hQmax hη hη₈ κle
    hP₀ T₀ C₀ inv₀ η₀ mass₀ prev mean Ppay timeInv εInv Wcap
  let R := radius.choose
  have hRlo := radius.choose_spec.1
  have hRhi := radius.choose_spec.2.1
  let assemble := @radius.choose_spec.2.2
  refine Exists.intro R ⟨hRlo,hRhi,?_⟩
  intro hp I S O Ω P Z base hFinite hNorm p Tparent N u hN hParent sol φ V W U remainder
    hW hφ hV hCancel hGraph flow D A Kmax hKmax hPhysical
  have hR : 1 ≤ R := (le_max_right T 1).trans ((le_max_right _ _).trans hRlo)
  obtain ⟨v,c,hv,hc,hEq,hSlice,hRep,⟨Pc⟩,⟨Pv⟩,_,hResidual⟩ :=
    exists_preparedPacket_closed_background_of_phase_sum hT hp (zero_le_one.trans ha.le) ha' hR hParent
      b N base sol φ V hW hφ hV hCancel hFinite hGraph
  obtain ⟨M⟩ := hPhysical v c hv hc hEq Pc Pv hResidual
  obtain ⟨lift,hLift⟩ := exists_orderReadouts_of_carlemanOrderNorm_ne_top hp P base hFinite
  have lifts (q : ℕ) : ∃ u : ScaledSoundCorrectionSpace hT.le hp (b+q), P q u = base :=
    ⟨lift q,hLift q⟩
  have hVelocity : EqOn v
      (fun z => (W z).fst+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • (V j (phaseGraph freq φ z)).fst) S := by
    intro z hz
    simpa only [U,Prod.fst_add,Prod.fst_sum,Prod.smul_fst] using congrArg Prod.fst (hEq hz)
  have head := preparedPacket_pulled_firstProfile_transverse flow.maps (fun z => (W z).fst)
    flow.regularity φ flow.m flow.l V flow.differentiableForward flow.phase flow.phaseDerivative flow.transverse
  let rate := 2*freq⁻¹*((D*flow.C₁:ℝ≥0):ℝ)+
    ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*((D*flow.C₃:ℝ≥0):ℝ)
  let F := max 1 (flow.J*Real.toNNReal (1+freq*(rate*T)*Real.exp 1))
  have budget : rate*T ≤ 1 ∧ (F:ℝ) ≤ Kmax :=
    preparedPacket_profileFlow_budgets hT.le hf N flow.J flow.Q flow.C₁ flow.C₃ flow.frequency
  obtain ⟨packetFlow⟩ := exists_preparedPacket_closedFlow_of_profile_jets hT hf hN V flow.l flow.labelNorm
    (fun z => (W z).fst) v φ flow.maps flow.J flow.Q flow.C₁ flow.C₃ M.speed M.jacobian M.jacobianLipschitz
    hW.continuousOn.fst flow.regularity flow.initial flow.differentiableForward flow.phase flow.distortion
    flow.inverseBound flow.inverseLipschitz head
    (fun j hj => ⟨(hV j hj).1.of_le (by simp),flow.profileBound j hj⟩)
    budget.1 hVelocity hv Pv M.velocityCaps M.jacobianBound
  have hF : (1:ℝ) ≤ (F:ℝ) := by
    have h : (1:ℝ≥0) ≤ F := le_max_left _ _
    simpa only [NNReal.coe_one] using (NNReal.coe_le_coe.mpr h)
  have hSecond : T*(M.jacobianLipschitz:ℝ)*(F:ℝ)^4 ≤ Y :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ F.coe_nonneg budget.2 4)
      (mul_nonneg hT.le M.jacobianLipschitz.coe_nonneg)).trans M.secondFlowCap
  have hSmooth (t : I) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) := by
    exact energyPairMap.contDiff.comp (((hSlice t).2.sub contDiff_const).prodMk (hSlice t).1)
  exact assemble M.K0 M.e0 M.Q0 hF (by positivity) M.Kcap M.eCap (budget.2.trans hKmax) hSecond
    M.timeMass M.timeCurvature base lifts hNorm c v hc hv Pc Pv hSmooth hRep M.state M.firstOrder
    M.massIntegral M.signedCurvature M.D M.measurableEnvelope M.decreasingEnvelope
    M.nonnegativeEnvelope M.radialCover M.radialBudget packetFlow

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 25000000 in
theorem exists_preparedPacket_trialNeighborhood_of_closed_phase_sum
    {B Cinv κ₀ Qmax : ℝ} (hB : 1 ≤ B) (hi : 1 ≤ Cinv) (hk₀ : 0 ≤ κ₀)
    (bLin b : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+8 ≤ b) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∀ {T freq G a P₀ ε C η Rprev Rmean : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G → 1 < a → a ≤ (3:ℝ)/2 →
      0 < ε → 0 ≤ C → ε^(4/3:ℝ) ≤ Qmax → 0 < η → η < 1/8 → κ₀ ≤ η →
    let Y := Real.exp (B*G)
    2 ≤ P₀ → T ≤ P₀ → C ≤ P₀ → Cinv ≤ P₀ → η⁻¹ ≤ P₀ → massEstimateConstant ≤ P₀ →
    Rprev ≤ P₀^39 → Rmean ≤ P₀^39 → P₀^276 ≤ Y →
    T⁻¹ ≤ Y → ε⁻¹ ≤ Y →
    1+(a-1)⁻¹+(1+(4*a-1)⁻¹)^(1/4:ℝ) ≤ Y →
    ∃ R : ℝ, max (max Rprev Rmean) (max T 1) ≤ R ∧ R ≤ P₀^276 ∧
    let hp := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hp 2 (Nat.le_add_right b m)
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 b
    ∀ (base : ScaledSoundCorrectionSpace hT.le hp b),
      carlemanOrderNorm G freq P base ≠ ⊤ → ‖base‖ ≤ Y →
    ∀ {p Tparent : ℝ} {N : ℕ} {u : Flow}, 2 ≤ N → T ≤ Tparent →
    ∀ (_ : SolvesOn u Tparent) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile),
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let remainder := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ φ S →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ k < N, EqOn (soundProfileCoefficient N k W φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) →
    ∀ flow : PreparedPacketPhaseFlowData T freq N (fun z => (W z).fst) φ V,
    let D := flow.Q+flow.J*max 1 flow.J
    let A := T*(2*((D*flow.C₁:ℝ≥0):ℝ)+((Finset.Icc 3 N).card:ℝ)*((D*flow.C₃:ℝ≥0):ℝ))
    let Kmax := max 1 ((flow.J:ℝ)*(1+A*Real.exp 1))
    Kmax ≤ Y →
    (∀ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v → ContDiff ℝ 2 c → EqOn (fun z => (v z,c z)) U S →
      ClosedBackgroundSobolevPath hT c 1 → ClosedBackgroundSobolevPath hT v 0 →
      EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • remainder (phaseGraph freq φ z)) S →
      Nonempty (PreparedPacketNewtonMargins T P₀ ε η Y Kmax c v)) →
    ManuscriptNewtonTrialNeighborhood hT.le hp (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base := by
  intro d₀ k₀ dLow
  let answer := exists_preparedPacket_trialNeighborhood_of_closed_phase_sum_with_existing_radii
    (Qmax := Qmax) hB hi hk₀ bLin b hLin hb
  let Bphys := answer.choose
  let γ := answer.choose_spec.choose
  have facts := answer.choose_spec.choose_spec
  refine Exists.intro Bphys (Exists.intro γ ⟨facts.1,facts.2.1,?_⟩)
  intro T freq G a P₀ ε C η Rprev Rmean hT hf hG hLog ha ha' hε hC hQmax hη hη₈ κle Y
    hP₀ T₀ C₀ inv₀ η₀ mass₀ prev mean
  have hPow : P₀^39 ≤ P₀^276 := pow_le_pow_right₀ (one_le_two.trans hP₀) (by decide)
  exact facts.2.2 hT hf hG hLog ha ha' hε hC hQmax hη hη₈ κle
    hP₀ T₀ C₀ inv₀ η₀ mass₀ (prev.trans hPow) (mean.trans hPow)

end ChaplyginBlowup.Acoustic
