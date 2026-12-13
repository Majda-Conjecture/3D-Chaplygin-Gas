import ChaplyginBlowup.SecondNewtonFiniteTrialOnFirstParent
import ChaplyginBlowup.SecondPacketComparisonsOnSelectedChild
import ChaplyginBlowup.SecondPacketFiniteCenterReadout
import ChaplyginBlowup.SecondPacketTargetFrame
import ChaplyginBlowup.SecondPacketExactOuterUpdate
import ChaplyginBlowup.ExactOuterNextWindowOnCorrectedParticles
import ChaplyginBlowup.SecondPacketExactCenterOnRay
import ChaplyginBlowup.SecondPacketExactHessianIncrement
import ChaplyginBlowup.SecondPacketFiniteEnthalpyAtFrequency
import ChaplyginBlowup.OuterCorrectedSlowVelocityGradient
import ChaplyginBlowup.SecondPacketClosedVelocityCap

/-! Construct the second exact layer and its update from one certified
first child and that child's actual geometric and radial inputs. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

theorem ExactPacketWeightedFlowClass.mono_cost {T a R G C C' : ℝ} {Φ : ℝ → Space ≃ₜ Space}
    {v : SpaceTime → Space} {u : Icc (0:ℝ) T → Space → AcousticFibre}
    (h : ExactPacketWeightedFlowClass a R G C Φ v u) (hG : 0 ≤ G) (cost : C ≤ C') :
    ExactPacketWeightedFlowClass a R G C' Φ v u := by
  obtain ⟨ζ,H,A,hH,hA,paid,rest⟩ := h
  exact ⟨ζ,H,A,hH,hA,paid.trans (mul_le_mul_of_nonneg_right cost hG),rest⟩

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Seed
open Acoustic Angle Ray TimeSobolev Helmholtz EulerPacketMovingFrame

/-- The data retained from a single choice of the second Newton correction. -/
inductive SecondPacketReadout where
  | comparison
  | window
  | ray
  | curvature
  | parent
  | parentWithTrial

def SecondPacketReadout.ofFlags (retainWindow retainRay : Bool) : SecondPacketReadout :=
  if retainRay then .ray else if retainWindow then .window else .comparison

def SecondPacketReadout.keepsCurvature : SecondPacketReadout → Bool
  | .curvature | .parent | .parentWithTrial => true
  | _ => false

def SecondPacketReadout.firstBudget (r : SecondPacketReadout) : ℝ :=
  if r.keepsCurvature then 1/2 else 1

/-- The second Newton correction, its exact successor and both comparisons
on this particular first layer. The radial moment is on the supplied seed clock.
The ray readout includes the next window and the full closed-time center split. -/
def HasSecondPacketExactUpdate {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (q N : ℕ) (Dq Rold Rexp Tbudget δbudget CflowNew : ℝ) (retainWindow : Bool := false)
    (retainRay : Bool := false)
    (readout : SecondPacketReadout := .ofFlags retainWindow retainRay)
    (curvature : ExactOuterLayer μ z 2 → Prop := fun next => PhysicalPacketHessianIncrement child.nextPacketStop
      (μ^2*(outerPacketHessianCost*outerShearSize z 1*outerShearSize z 2))
      (μ^2*outerPacketSignedHessianCost μ z 1) child.flow next.flow) : Prop :=
  let T := child.nextPacketStop
  let I := Icc (0:ℝ) T
  let freq := outerLayerFrequency z 1
  let Cfast := 2*(64*Real.exp 6+1)
  let cost := outerLayerRadialCost (5*(Cfast+3)) z 1
  let νr := (volume : Measure ℝ).restrict (Ioi 0)
  ∃ (Rcorr : ℝ) (Z : SpaceTime → SoundState) (next : ExactOuterLayer μ z 2)
    (correction : ClosedSeedNewtonSolution Z T (5/4) Rcorr (freq^(-(N:ℝ)+Dq)) q)
    (step : ExactOuterLayerUpdate q (64*Real.exp 6+3) cost child next),
  1 ≤ Rcorr ∧ Rold ≤ Rcorr ∧ T ≤ Rcorr ∧ Rcorr ≤ Real.exp (Rexp*z^2) ∧
  next.flow = correction.flow ∧ next.target = child.nextPacketTarget ∧
  |next.coupling/child.coupling-1| ≤ 22*(outerFrameScale z 1 ^ 4)⁻¹ ∧
  |Real.log next.coupling| ≤ 132*(outerFrameScale z 0 ^ 4)⁻¹ ∧
  AntitoneOn step.envelope (Ioi 0) ∧ Measurable step.envelope ∧
  eLpNorm step.envelope 1 νr+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm step.envelope 4 νr ≤
    ENNReal.ofReal (δbudget*μ^2) ∧
  ∃ (Φnext : ℝ → Space ≃ₜ Space) (vNew : SpaceTime → Space) (uNew : I → Space → AcousticFibre),
  (∀ (s : I) x, next.flow.v s x = vNew (s,x) ∧
    (next.flow.ρ s x)⁻¹ = (uNew s x).fst+1 ∧ next.flow.v s x = (uNew s x).snd) ∧
  let flow := ExactPacketWeightedFlowClass (5/4) Rcorr (1+Real.log freq) CflowNew Φnext vNew uNew
  let window := OuterParentOnNextWindow next T Rcorr (CflowNew*(1+Real.log freq)) packetNextParentDerivativeCost Φnext
  match readout with
  | .comparison => flow
  | .window => flow ∧ window
  | .ray => flow ∧ window ∧ SecondPacketExactCenterOnRay child next
  | .curvature => flow ∧ window ∧ SecondPacketExactCenterOnRay child next ∧
      (2 ≤ q → curvature next)
  | .parent => flow ∧ window ∧ SecondPacketExactCenterOnRay child next ∧
      OuterClosedSlowVelocityGradient μ T (outerShearSize z 2) next.flow ∧ (2 ≤ q → curvature next)
  | .parentWithTrial => (flow ∧ window ∧ SecondPacketExactCenterOnRay child next ∧
      OuterClosedSlowVelocityGradient μ T (outerShearSize z 2) next.flow ∧ (2 ≤ q → curvature next)) ∧
      SecondNewtonFiniteTrialOnFirstParent child N Rcorr Rexp Z

/-- Transfer a curvature conclusion without choosing a different corrected solution. -/
theorem HasSecondPacketExactUpdate.map_readout {μ z : ℝ} {first : ExactOuterLayer μ z 1}
    {q N : ℕ} {Dq Rold Rexp Tbudget δbudget CflowNew : ℝ} {win ray : Bool}
    {readout : SecondPacketReadout} {P Q : ExactOuterLayer μ z 2 → Prop}
    (update : HasSecondPacketExactUpdate first q N Dq Rold Rexp Tbudget δbudget CflowNew win ray readout P)
    (map : readout.keepsCurvature = true → ∀ next, P next → Q next) :
    HasSecondPacketExactUpdate first q N Dq Rold Rexp Tbudget δbudget CflowNew win ray readout Q := by
  obtain ⟨R,Z,next,correction,step,hR,hOld,hT,hCap,same,target,ratio,log,anti,meas,moments,
    Φ,v,u,agree,data⟩ := update
  refine ⟨R,Z,next,correction,step,hR,hOld,hT,hCap,same,target,ratio,log,anti,meas,moments,Φ,v,u,agree,?_⟩
  cases readout with
  | comparison => exact data
  | window => exact data
  | ray => exact data
  | curvature => exact ⟨data.1,data.2.1,data.2.2.1,fun hq => map rfl next (data.2.2.2 hq)⟩
  | parent => exact ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1,fun hq => map rfl next (data.2.2.2.2 hq)⟩
  | parentWithTrial =>
    obtain ⟨⟨flow,window,center,velocity,curvature⟩,trial⟩ := data
    exact ⟨⟨flow,window,center,velocity,fun hq => map rfl next (curvature hq)⟩,trial⟩


set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 65000000 in
theorem exists_second_outer_layer_update_on_selected_first_child
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {Cinv κ₀ Qmax η : ℝ} (hi : 1 ≤ Cinv) (hk₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (hη : 0 < η) (hη₈ : η < 1/8) (hκη : κ₀ ≤ η)
    (bLin bStar : ℕ) (hLin : 5 ≤ bLin)
    (Cflow Cnext CH δbudget : ℝ) (hFlow : 0 ≤ Cflow) (hNext : 0 ≤ Cnext) (hδbudget : 0 < δbudget)
    (retainWindow : Bool := false) (retainRay : Bool := false)
    (readout : SecondPacketReadout := .ofFlags retainWindow retainRay) :
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let _dLow := ((max d₀ (max k₀ 2)+1:ℕ):ℝ)
    let εprefix := secondPacketPrefixRadialTolerance basis bLin hLin
    let εsolver := secondPacketNewtonRadialTolerance basis hi hk₀ hQmax bLin bStar hLin
    ∃ Csolver : ℝ, 0 < Csolver ∧
    ∀ q : ℕ, 1 ≤ q →
    let b := max (q+6) (max (bStar+6) (bLin+10))
    let _hb : bLin+10 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    ∃ Bphys γ : ℝ, 0 ≤ Bphys ∧ 0 < γ ∧
    ∃ (Cq Dq CflowNew : ℝ) (Nmin : ℕ), 0 < Cq ∧ 1 ≤ CflowNew ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
    ∀ {N : ℕ}, Nmin ≤ N → ∀ (degree : ℕ), 101 ≤ degree → ∀ {Cmajor Er ε : ℝ},
      1 ≤ Cmajor → 0 ≤ Er → 0 < ε → ε ≤ εsolver → ε^(4/3:ℝ) ≤ Qmax →
    ∃ Ecap Rexp : ℝ, 0 < Ecap ∧ 1 ≤ Rexp ∧ ∀ᶠ z : ℝ in atTop,
    ∀ {μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ absPhys timeBudget δ Rw Tbudget : ℝ}
      {child : ExactOuterLayer μ z 1} {old₀ : ExactOuterLayer μ z 0} {Φ : ℝ → Space ≃ₜ Space}
      {ray : FirstOuterRayPhysicalFlow μ Sslow ℓfirst K (Function.uncurry old₀.flow.v)} {hμ : 0 < μ}
      {freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst : ℝ}
      {qFirst b₀ bFirst Nfirst : ℕ} {hFreq : 1 ≤ freqFirst} {hRold : 1 ≤ Rold} {hbFirst : 6 ≤ bFirst},
      (cert : IsFirstPacketExactOuterChild ray hμ hFreq hRold qFirst b₀ bFirst hbFirst Nfirst RmeanFirst U Pparent P₀
        Yquarter εfirst X Ch εsolverFirst CsolverFirst BphysFirst γFirst CqFirst DqFirst child) →
      0 ≤ Tbudget → μ*Tbudget ≤ 1 → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) →
      ray.data.targetTime = outerSlowWidth z 0 → Sslow ≤ 1 → Sslow ≤ seedTime →
      Bflow ≤ Cflow*(1+z^2) → Rold ≤ Real.exp (Er*z^2) → Rw ≤ Real.exp (Er*z^2) →
      (window : FirstChildOnNextPacketWindow child (Sslow/μ) Rold Bflow Cnext) →
      FirstChildSecondCenterData child (Sslow/μ) Rold Bflow Cnext seedTime absolute budget ζ Φ →
      FirstChildSlowGradientOnWindow ray child →
      ExactPhysicalPacketCurvature (Sslow/μ) absPhys timeBudget child.flow →
      timeBudget ≤ min (1/2) (1-4*η) → 0 ≤ absPhys → budget ≤ 1 →
      0 ≤ δ → δ ≤ annularDensityThreshold*(1/2)/4 → 21*δ ≤ min (min εprefix 1) ε → 1 ≤ Rw →
      SeedSpatialRadialEnvelope child.nextPacketStop (ENNReal.ofReal δ) child.flow →
      SecondPacketActualGeometryWithHistory child Φ Cnext CH →
      |child.coupling-1| ≤ 22*(outerFrameScale z 0 ^ 4)⁻¹ →
      HasSecondPacketExactUpdate child q N Dq Rold Rexp Tbudget δbudget CflowNew retainWindow retainRay readout := by
  intro d₀ k₀ dLow εprefix εsolver
  obtain ⟨Csolver,hCsolver,pick⟩ :=
    exists_second_packet_comparisons_on_selected_child basis hi hk₀ hQmax hη hη₈ hκη
      bLin bStar hLin Cflow Cnext CH δbudget hFlow hNext hδbudget
  refine ⟨Csolver,hCsolver,?_⟩
  intro q hq b hb
  obtain ⟨Bphys,γ,hBphys,hγ,Cq,Dq,CflowNew,Nmin,hCq,hFlowNew,hDq,hNmin,choose⟩ := pick q hq
  let Cnew := max CflowNew (dLow*Bphys)
  have hNew : 1 ≤ Cnew := hFlowNew.trans (le_max_left _ _)
  refine ⟨Bphys,γ,hBphys,hγ,Cq,Dq,Cnew,Nmin,hCq,hNew,hDq,hNmin,?_⟩
  intro N hN degree hDegree Cmajor Er ε hMajor hEr hε hSmall hQ
  have h₂ : 2 ≤ N := (by decide : 2 ≤ 6).trans ((le_max_left _ _).trans (hNmin.trans hN))
  obtain ⟨Ecap,Rexp,hEcap,hRexp,selected⟩ := choose hN degree hDegree hMajor hEr hε hSmall hQ
  refine ⟨Ecap,max Ecap Rexp,hEcap,hRexp.trans (le_max_right _ _),?_⟩
  obtain ⟨zR,_,payRadius⟩ := exists_outer_packet_quarter_frequency_budget Rexp 1 zero_lt_one
  filter_upwards [selected,eventually_ge_atTop (11:ℝ),eventually_ge_atTop zR,
    eventually_packetNextParentOrderCost_le Cnew,eventually_exact_outer_next_window_on_corrected_particles,
    eventually_second_packet_finite_center_readout N h₂ Cflow Cnext CH Ecap hFlow hNext hEcap.le,
    eventually_second_packet_finite_enthalpy_at_frequency N h₂ Cflow Cnext Ecap hFlow hNext hEcap.le,
    eventually_second_packet_closed_velocity_cap N h₂ Cflow Cnext CH Ecap hFlow hNext hEcap.le]
    with z build hz radiusScale paid nextWindow finiteRead finiteEnthalpy finiteVelocity
  intro μ Sslow ℓfirst K Rold Bflow seedTime absolute budget ζ absPhys timeBudget δ Rw Tbudget
    child old₀ Φ ray hμ freqFirst RmeanFirst U Pparent P₀ Yquarter εfirst X Ch εsolverFirst CsolverFirst
    BphysFirst γFirst CqFirst DqFirst qFirst b₀ bFirst Nfirst hFreq hRold hbFirst cert
    hTbudget hClock hμ₁ mach target slow clock flowCost oldRadius rwRadius window center grad physical
    timeCap absPos budgetSmall δ₀ δCap δSmall hRw radial history firstRatio
  unfold HasSecondPacketExactUpdate
  intro T I freq Cfast cost νr
  obtain ⟨hτ,hn,ξ,u,hu,past,D,F,F₁,Zg,Z₁,geom,scale,oldSize,earlySize,peakSize,positive,decay,
    coeff,Ψ,g,Rmean,Ucost,Ugrad,same,hRwmean,_,hUA,hAU,hBudget,peakPrice,readAmp,P,_,secondCoefficient,common,
    hf,Rcorr,hRadius,hOldCorr,hMeanCorr,hTCorr,rCorr,A,M,comp,readRadial⟩ :=
    build cert hTbudget hClock hμ₁ mach target slow clock flowCost oldRadius rwRadius window center grad physical timeCap
      absPos budgetSmall δ₀ δCap δSmall hRw radial history
  let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  let t : I := ⟨child.nextPacketTarget,(window.1.trans window.2.1).le,window.2.2.2.2.1.le⟩
  let ℓ := Real.exp (-8*z^2)
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
    (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
  let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
  let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
  let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
  let Peak := 8*Real.exp 6*D.δ*D.hchild/D.s₀
  let Z (w : SpaceTime) := (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
    (P.mean i w+P.oscillation i (phaseGraph freq φ w))
  let Q := Real.exp (Real.log freq/4)
  let m (s : I) := normal (s,0)
  let amp (s : I) := u 0 (μ*s)
  have amplitude (s : I) : 0 < D.amplitude*g s ∧ D.amplitude*g s ≤ Peak :=
    ⟨mul_pos positive (readAmp s).2.1,(readAmp s).2.2.1⟩
  obtain ⟨hQ₄,hQFreq,hQMach,smooth,midpoint,height⟩ :=
    finiteRead hμ hμ₁ mach slow (hRw.trans hRwmean) flowCost window center grad same coeff hu geom
      oldSize earlySize peakSize P (hUA.trans hAU) hAU hBudget peakPrice amplitude common
  have hx : 12000 ≤ outerFrameScale z 0 := by
    exact (by norm_num : (12000:ℝ) ≤ 11^4).trans (pow_le_pow_left₀ (by norm_num) hz 4)
  obtain ⟨_,_,_,hNextCoupling,hNextTilt,hRatio,hCoupling,hLog,hTilt⟩ :=
    center.second_target_frame hμ ((by norm_num : (2:ℝ) ≤ 11).trans hz) hx window firstRatio geom
  obtain ⟨rayTime,rayMatrix,rayNormal,rayAmp⟩ := center.second_target_ray_identity hμ window geom
  have geometryData := geom
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,conclusion⟩ := geometryData
  have aRange : D.nextCoupling ∈ Icc (1/2) 2 := hNextCoupling ▸ hCoupling
  have tiltRange : D.nextTilt*(outerFrameScale z 2)^2 ∈ Icc (1/2) 2 := hNextTilt ▸ hTilt
  let τ := μ*(t:ℝ)
  have τRange : τ ∈ Icc (0:ℝ) Sslow := by
    refine ⟨mul_nonneg hμ.le t.property.1,?_⟩
    change μ*(t:ℝ) ≤ Sslow
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp (t.property.2.trans window.2.2.2.2.2.1.le)
  have cap : ‖μ⁻¹ • fderiv ℝ (child.flow.v t) 0‖ ≤ (64*Real.exp 6+3)*outerShearSize z 1 := by
    have h := (grad.1 ⟨τ,τRange⟩ 0).1
    change ‖μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) 0‖ ≤ _ at h
    rwa [show τ/μ = t by unfold τ; field_simp] at h
  have oldLe : child.target ≤ T := window.2.1.le.trans t.property.2
  have lpos : 0 < ℓ := Real.exp_pos _
  have lsmall : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  obtain ⟨next,correction,step,sameFlow,targetNext,pNext,qNext,_,anti,meas,rBudget,Φnext,vNew,uNew,agree,weighted,parentData⟩ :=
    exists_outer_layer_update_of_same_corrected_graph (n := 1)
      (ηangle := ℓ) (α := D.amplitude) (Z := Z) hμ hq hLin hb hRadius hT oldLe t.property cap
      φ a conclusion ((by norm_num : (1:ℝ) ≤ 11).trans hz) hf m amp
      rayTime rayMatrix rayNormal rayAmp aRange tiltRange smooth hQ₄ hQFreq hQMach lpos lsmall
      (fun s => (midpoint s).1) (fun s => (midpoint s).2.1) (fun s => (midpoint s).2.2.1) height
      (fun s => by simpa only [manuscript_angular_profile_eq] using (midpoint s).2.2.2) comp readRadial
  have coupling : next.coupling = D.nextCoupling := by
    unfold ExactOuterLayer.coupling
    rw [step.parentAtTarget,targetNext,pNext,qNext]
    exact hNextCoupling
  have radius := rCorr.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right Ecap Rexp) (sq_nonneg z)))
  refine ⟨Rcorr,Z,next,correction,step,hRadius,hOldCorr,hTCorr,radius,
    sameFlow,targetNext,?_,?_,anti,meas,rBudget,Φnext,vNew,uNew,agree,?_⟩
  · rw [coupling,← hNextCoupling]
    exact hRatio
  · rw [coupling,← hNextCoupling]
    exact hLog
  · let G := 1+Real.log freq
    have oneG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hf)
    have hG := zero_le_one.trans oneG
    have fields := weighted.mono_cost hG (le_max_left CflowNew (dLow*Bphys))
    have hdLow : 0 ≤ dLow := Nat.cast_nonneg _
    have motion := parentData oneG (le_add_of_nonneg_left zero_le_one) hγ.le hdLow
    have enlarge : dLow*(Bphys*G) ≤ Cnew*G := (mul_assoc _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hG)
    have nextSlab := nextWindow hμ child next correction Φnext sameFlow targetNext window.1.le
      hRadius hTCorr (rCorr.trans (payRadius z radiusScale 1).2.2.1) (zero_le_one.trans hNew)
      (paid 2) (motion.mono_distortion enlarge)
    have order : Dq+(q:ℝ)+20 ≤ (N:ℝ) := calc
      _ ≤ (⌈Dq⌉₊:ℝ)+q+20 := by gcongr; exact Nat.le_ceil _
      _ ≤ _ := by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (hNmin.trans hN)) :
        ⌈Dq⌉₊+q+20 ≤ N)
    have actualRay : SecondPacketExactCenterOnRay child next := by
      obtain ⟨E,shear⟩ := correction.center_velocity_shear_from_finite_packet hq order smooth hμ
        hQ₄ hQFreq hQMach lpos lsmall child.flow φ a m amp (fun s => (midpoint s).1)
        (fun s => (midpoint s).2.1) (fun s => (midpoint s).2.2.1)
        (fun s => by simpa only [manuscript_angular_profile_eq] using (midpoint s).2.2.2)
      obtain ⟨_,_,_,initial,particles,smoothΦ,smoothInv,_,_,_,_,_,rayRates⟩ := center.1
      have parentParticles : OuterCenterParticleFlow μ T child.flow Φ :=
        ⟨particles,smoothΦ,smoothInv,fun s hs => (center.2.2.1 s hs).1,rayRates.1⟩
      have ratioNext : |next.coupling/child.coupling-1| ≤ 22*(outerFrameScale z 1 ^ 4)⁻¹ := by
        change |EulerPacketMovingFrame.frameMatrix next.parentGradient next.normal next.amplitudeDirection 0 1/
          child.coupling-1| ≤ _
        rw [step.parentAtTarget,targetNext,pNext,qNext]
        exact hRatio
      have matrix : D.M D.center D.targetTime = next.parentGradient := by
        rw [step.parentAtTarget,targetNext]
        exact rayMatrix
      have compression := Ray.PhysicalGeometryConclusion.target_compression_on_activation_clock conclusion
      change ⟪EulerPacketNormalizedPrimary.unit (D.r D.center D.targetTime),
        D.M D.center D.targetTime (EulerPacketNormalizedPrimary.unit (D.r D.center D.targetTime))⟫_ℝ ≤ _ at compression
      rw [matrix,rayNormal,← pNext,rayTime,geom.2.1] at compression
      refine ⟨Φ,initial,parentParticles,CH,hτ,hn,ξ,u,D,F,F₁,Zg,Z₁,hu,geom,t,targetNext.symm,pNext,
        qNext,height,?_,⟨firstRatio,ratioNext⟩,E,?_⟩
      · rwa [targetNext]
      · intro s
        rw [sameFlow]
        exact shear s
    have measuredHessian (hq₂ : 2 ≤ q) : PhysicalPacketHessianIncrement T
        (μ^2*(outerPacketHessianCost*outerShearSize z 1*outerShearSize z 2))
        (μ^2*outerPacketSignedHessianCost μ z 1) child.flow next.flow := by
      rw [sameFlow]
      apply correction.second_packet_physical_hessian_increment child.flow hμ
        ((by norm_num : (10:ℝ) ≤ 11).trans hz) hq₂ order smooth hQ₄ hQFreq hQMach
      have finite := finiteEnthalpy hμ (hRw.trans hRwmean) flowCost window center same coeff hu geom
        P (common.mono le_rfl hAU) hBudget peakPrice amplitude secondCoefficient
      obtain ⟨_,_,leading⟩ := center.second_packet_physical_leading_hessian hμ window grad hu geom
        oldSize earlySize peakSize
      have height₂ := geom.2.2.2.2.2.2.1
      intro s x sound old H
      obtain ⟨_,_,val,gradient,hessian,rem,split,bound⟩ := finite s x
      let fast := leadingPacketEnthalpyHessian (normal (s,x)) 1
        (⟪normal (s,x),velocityJacobian coeff.V (s,x) (a (s,x))⟫_ℝ*deriv (Angle.profile ℓ) (freq*φ (s,x)))
      have soundEq : (fun y : Space => coeff.C (s,y)) = old :=
        funext (fun y => coeff.sound_eq ⟨s.property,mem_univ y⟩)
      have velocityEq : velocityJacobian coeff.V (s,x) = velocityJacobian (Function.uncurry child.flow.v) (s,x) := by
        rw [velocityJacobian,velocityJacobian,eq_spatial_slice_of_eqOn coeff.velocity_agree s.property]
      refine ⟨val,gradient,hessian,fast,rem,?_,bound,?_⟩
      · rw [← soundEq]
        exact split
      · dsimp only [fast]
        rw [velocityEq,← height₂]
        exact (leading s x (freq*φ (s,x))).2
    have slowGradient : OuterClosedSlowVelocityGradient μ T (outerShearSize z 2) next.flow := by
      rw [sameFlow]
      have hz₃ := (by norm_num : (3:ℝ) ≤ 11).trans hz
      obtain ⟨doubled,machPaid⟩ := outer_positive_slow_gradient_scales hz₃ mach 0
      obtain ⟨_,errSmall,_⟩ := packet_newton_hessian_accuracy_of_retained_order
        ((by norm_num : (2:ℝ) ≤ 4).trans hQ₄) hQFreq order
      have finite := finiteVelocity hμ hμ₁ mach slow (hRw.trans hRwmean) flowCost window center grad
        same coeff hu geom oldSize earlySize peakSize P hUA hAU hBudget peakPrice amplitude common
      have costFits : 64*Real.exp 6+3 ≤ outerPacketVelocityGradientCost := by
        unfold outerPacketVelocityGradientCost
        linarith only [Real.exp_pos 6]
      exact correction.slow_gradient_of_finite_cap hq smooth hμ errSmall (Real.exp_nonneg _)
        costFits doubled machPaid finite.2
    have literal : SecondNewtonFiniteTrialOnFirstParent child N Rcorr (max Ecap Rexp) Z := by
      obtain ⟨_,_,_,initial,particles,smoothΦ,smoothInv,_,_,_,_,_,rayRates⟩ := center.1
      have motion : OuterCenterParticleFlow μ T child.flow Φ :=
        ⟨particles,smoothΦ,smoothInv,fun s hs => (center.2.2.1 s hs).1,rayRates.1⟩
      exact ⟨Φ,hT,initial,motion,CH,hτ,hn,ξ,u,D,F,F₁,Zg,Z₁,hu,geom,coeff,Ψ,g,Rmean,Ucost,Ugrad,
        same,hRw.trans hRwmean,hMeanCorr,hUA,hAU,
        hBudget.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg z)),fun s => (readAmp s).1,P,common,rfl,trivial⟩
    cases readout with
    | comparison => exact fields
    | window => exact ⟨fields,nextSlab⟩
    | ray => exact ⟨fields,nextSlab,actualRay⟩
    | curvature => exact ⟨fields,nextSlab,actualRay,measuredHessian⟩
    | parent => exact ⟨fields,nextSlab,actualRay,slowGradient,measuredHessian⟩
    | parentWithTrial => exact ⟨⟨fields,nextSlab,actualRay,slowGradient,measuredHessian⟩,literal⟩


end ChaplyginBlowup.Seed
