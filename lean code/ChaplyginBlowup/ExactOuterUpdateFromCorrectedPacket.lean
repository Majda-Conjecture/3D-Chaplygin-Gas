import ChaplyginBlowup.PacketClosedParentData
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.PreparedPacketExactChildComparisons
import ChaplyginBlowup.PreparedPacketClosedPhysicalSolution
import ChaplyginBlowup.ExactPacketCenterPeakOnLayer
import ChaplyginBlowup.ExactOuterChildAtRayTarget
import ChaplyginBlowup.ExactOuterNextPacketWindow
import ChaplyginBlowup.OuterMachRadialCosts

/-! Assemble an arbitrary outer-layer update from the one finite graph
and its correction. Retain the physical state and initialized smooth
particles of this same child for the next packet. -/

noncomputable section
open Set MeasureTheory InnerProductSpace EulerPacketNormalizedPrimary
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Sobolev EulerPacketMovingFrame

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 21000 in
set_option maxHeartbeats 65000000 in
theorem exists_outer_layer_update_of_same_corrected_graph
    {μ z Bcap Tbudget δ Rmean Rcorr r A M Q ηangle α : ℝ}
    {q bLin b N n : ℕ} {parent : ExactOuterLayer μ z n}
    (hμ : 0 < μ) (hq : 1 ≤ q) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hR : 1 ≤ Rcorr)
    (hT : 0 < parent.nextPacketStop) (hOld : parent.target ≤ parent.nextPacketStop)
    (hTarget : parent.nextPacketTarget ∈ Icc (0:ℝ) parent.nextPacketStop)
    (hP : ‖μ⁻¹ • fderiv ℝ (parent.flow.v parent.nextPacketTarget) 0‖ ≤ Bcap*outerShearSize z n)
    {G dLow Bphys γ Cq Dq Cflow Cinv κ₀ Qmax ε Csolver : ℝ}
    {Z : SpaceTime → SoundState} {cParent : SpaceTime → ℝ} {vParent : SpaceTime → Space}
    (φ : SpaceTime → ℝ) (a : SpaceTime → Space)
    {Label : Type*} {Dgeom : PhysicalGeometryData Label} {F F₁ W W₁ : ℝ → ℝ}
    (geometry : PhysicalGeometryConclusion Dgeom F F₁ W W₁) (hz : 1 ≤ z) :
    let T := parent.nextPacketStop
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let t : I := ⟨parent.nextPacketTarget,hTarget⟩
    let freq := outerLayerFrequency z n
    let Cfast := 2*(64*Real.exp 6+1)
    let cost := outerLayerRadialCost (5*(Cfast+3)) z n
    let err := freq^(-(N:ℝ)+Dq)
    let Benv (x : ℝ) := A*(Iio (2*r)).indicator (fun _ => (1:ℝ)) x+
      M*radialPowerEnvelope (5/4) Rmean x+(6*err)*radialPowerEnvelope (5/4) Rcorr x
    let νr := (volume : Measure ℝ).restrict (Ioi 0)
    let cOld (w : SpaceTime) := (parent.flow.ρ w.1 w.2)⁻¹
    let vOld := Function.uncurry parent.flow.v
    ∀ (hf : 1 ≤ freq) (m amp : I → Space),
    let p := unit (m t)
    let qDir := unit (amp t)
    let B := μ⁻¹ • fderiv ℝ (parent.flow.v t) 0
    Dgeom.targetTime = μ*(t:ℝ) →
    Dgeom.M Dgeom.center Dgeom.targetTime = B →
    Dgeom.r Dgeom.center Dgeom.targetTime = m t → Dgeom.w Dgeom.center Dgeom.targetTime = amp t →
    Dgeom.nextCoupling ∈ Icc (1/2) 2 → Dgeom.nextTilt*(outerFrameScale z (n+1))^2 ∈ Icc (1/2) 2 →
    ContDiffOn ℝ ∞ Z S → 4 ≤ Q → Q^4 = freq → μ⁻¹ ≤ Q → 0 < ηangle → ηangle ≤ 1 →
    (∀ s : I, φ (s,0) = 0) →
    (∀ s : I, HasFDerivAt (fun x => φ (s,x)) (innerSL ℝ (m s)) 0) →
    (∀ s : I, a (s,0) = (μ*α) • amp s) →
    α*(‖m t‖*‖amp t‖)/ηangle = outerShearSize z (n+1) →
    (∀ s : I,
      let fast := (fderiv ℝ (fun x => φ (s,x)) 0).smulRight
        (deriv (ManuscriptPacketAngle.profile ηangle) (freq*φ (s,0)) • a (s,0))
      ‖fderiv ℝ (fun x => (Z (s,x)).fst) 0-fderiv ℝ (parent.flow.v s) 0-fast‖ ≤ Q/freq) →
    PreparedPacketCompleteChildOnGraphWithComparisons (d := 1/2) (D := 2) (ν := 1/2) (Cinv := Cinv)
      (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
      G dLow Bphys γ Cq Dq Cflow hT hf (by norm_num : 1 < (5:ℝ)/4) hR q bLin b N hLin hb Z
      parent.target Tbudget Rmean r A M cOld cParent vOld vParent →
    (∀ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space),
      PreparedPacketSpatialRadialDifference T Tbudget (5/4) Rmean Rcorr r A M (6*err) cParent cNew vParent vNew →
      (∫ x in Ioi (0:ℝ), Benv x) ≤ cost ∧
      eLpNorm Benv 1 νr+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm Benv 4 νr ≤ ENNReal.ofReal (δ*μ^2) ∧
      ∀ (s : I) x,
      ‖fderiv ℝ (fun y => cNew (s,y)-cOld (s,y)) x‖+
        ‖fderiv ℝ (fun y => vNew (s,y)-vOld (s,y)) x‖ ≤ Benv ‖x‖) →
    ∃ (child : ExactOuterLayer μ z (n+1))
      (correction : ClosedSeedNewtonSolution Z T (5/4) Rcorr err q)
      (step : ExactOuterLayerUpdate q Bcap cost parent child),
      child.flow = correction.flow ∧ child.target = t ∧ child.normal = p ∧ child.amplitudeDirection = qDir ∧
      step.envelope = Benv ∧ AntitoneOn step.envelope (Ioi 0) ∧ Measurable step.envelope ∧
      eLpNorm step.envelope 1 νr+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm step.envelope 4 νr ≤
        ENNReal.ofReal (δ*μ^2) ∧
      ∃ (Φ : ℝ → Space ≃ₜ Space) (vNew : SpaceTime → Space)
        (u : I → Space → AcousticFibre),
      (∀ (s : I) x, child.flow.v s x = vNew (s,x) ∧
        (child.flow.ρ s x)⁻¹ = (u s x).fst+1 ∧ child.flow.v s x = (u s x).snd) ∧
      ExactPacketWeightedFlowClass (5/4) Rcorr G Cflow Φ vNew u ∧
      (1 ≤ G → Real.log freq ≤ G → 0 ≤ γ → 0 ≤ dLow →
        PacketClosedParentData T Rcorr G (dLow*(Bphys*G)) child.flow Φ) := by
  intro T I S t freq Cfast cost err Benv νr cOld vOld hf m amp p qDir B
    rayTime rayMatrix rayNormal rayAmp hκ hβ smoothZ hQ hFreq hMach hAngle hAngle₁ hPhaseZero hDPhase hAmp hHeight hFinite result radialRead
  obtain ⟨base,vA,cA,_,_,hApprox,_,_,_,_,joint,_,tail⟩ := result
  obtain ⟨corr,u,U,ζ,hSol,hInit,hDensity,hParity,hState,_,hOrder,_,hGate,hPrice,_,_,hTrace,hSmooth,hTime,hDiff,hRep,hWeak,hL2,hWord,_,physical⟩ := tail
  obtain ⟨cNew,vNew,_,g,Φ,_,hvNew,vSmooth,⟨Pc⟩,⟨Pv⟩,hPhysical,_,_,start,regular,
    distortion,_,_,inverseJets,hFlow,hHistory,hRadial⟩ := physical
  let f : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
  obtain ⟨correction,same,read⟩ := ClosedSeedNewtonSolution.of_weighted_packet_readout hT u U ζ
    hApprox hSol hInit hParity hState hSmooth hTime hDiff hRep hWeak hL2 hWord hFlow
  have rayTarget : 0 ≤ Dgeom.targetTime := rayTime.symm ▸ mul_nonneg hμ.le t.property.1
  have targetTime : Dgeom.targetTime/μ = t := by rw [rayTime,mul_div_cancel_left₀ _ hμ.ne']
  have clock : Dgeom.targetTime/μ+6*outerSlowWidth z (n+1)/μ = T := by
    rw [targetTime]
    rfl
  obtain ⟨child,sameChild,hTarget',_,hMatrix,hNormal,hDirection,_,_⟩ :=
    correction.exists_exact_outer_child_at_ray_target (n := n) geometry hμ hz
      (by norm_num) (zero_lt_one.trans_le hR) rayTarget clock hκ hβ
  have targetEq : child.target = t := hTarget'.trans targetTime
  have childFlow : child.flow = f := sameChild.trans same
  have pEq : child.normal = p := hNormal.trans (congrArg unit rayNormal)
  have qEq : child.amplitudeDirection = qDir := hDirection.trans (congrArg unit rayAmp)
  have parentAt : child.parentGradient = μ⁻¹ • fderiv ℝ (parent.flow.v child.target) 0 := by
    rw [hMatrix,rayMatrix,targetEq]
  obtain ⟨E,hE,_,center⟩ := correction.center_peak_on_layer_target (parent := parent) (child := child)
    sameChild hμ hq hOrder smoothZ hQ hFreq hMach hAngle hAngle₁ φ a m amp hPhaseZero hDPhase hAmp
    t targetEq.symm parentAt pEq.symm qEq.symm hHeight hFinite
  have sameC (s : I) : (fun x => cNew (s,x)) = fun x => (f.ρ s x)⁻¹ :=
    funext fun x => (hPhysical s x).1.trans (read s x).2.symm
  have sameV (s : I) : (fun x => vNew (s,x)) = fun x => f.v s x :=
    funext fun x => (hPhysical s x).2.trans (read s x).1.symm
  have oldInside (s : Icc (0:ℝ) parent.target) : (s:ℝ) ∈ I := by
    exact ⟨s.property.1,s.property.2.trans hOld⟩
  obtain ⟨Bh,Vh,Bweak,Vweak,Brep,Vrep,history⟩ := hHistory
  obtain ⟨mBudget,small,grad⟩ := radialRead cNew vNew hRadial
  obtain ⟨meas,anti,nonneg,integrable,_,_,_⟩ := hRadial
  let step : ExactOuterLayerUpdate q Bcap cost parent child := {
    nextTarget := targetEq
    velocity := Vh
    sound := Bh
    velocitySpatial := fun s => Vweak q s
    soundSpatial := fun s => Bweak q s
    velocityRep := fun s => by
      rw [childFlow]
      have e := sameV (⟨s,oldInside s⟩ : I)
      exact (Vrep s).trans (Filter.EventuallyEq.of_eq (funext fun x =>
        congrArg (fun a : Space => a-parent.flow.v s x) (congrFun e x)))
    soundRep := fun s => by
      rw [childFlow]
      have e := sameC (⟨s,oldInside s⟩ : I)
      exact (Brep s).trans (Filter.EventuallyEq.of_eq (funext fun x =>
        congrArg (fun a : ℝ => a-(parent.flow.ρ s x)⁻¹) (congrFun e x)))
    historyBound := (norm_add_le _ _).trans (by rw [add_comm]; exact history q le_rfl)
    envelope := Benv
    integrable := integrable
    nonnegative := nonneg
    radialBudget := mBudget
    radialGradient := fun s hs x => by
      rw [targetEq] at hs
      rw [childFlow]
      let st : I := ⟨s,hs.1,hs.2.le⟩
      have h := grad st x
      change ‖fderiv ℝ ((fun y => cNew (st,y))-(fun y => cOld (st,y))) x‖+
        ‖fderiv ℝ ((fun y => vNew (st,y))-(fun y => vOld (st,y))) x‖ ≤ Benv ‖x‖ at h
      rw [sameC st,sameV st,add_comm] at h
      exact h
    parentAtTarget := parentAt
    peak := ⟨E,by rw [hMatrix,rayMatrix]; exact hP,hE,center⟩ }
  refine ⟨child,correction,step,sameChild,targetEq,pEq,qEq,rfl,anti,meas,small,Φ,vNew,u,?_,hFlow,?_⟩
  · intro s x
    rw [childFlow]
    exact ⟨(congrFun (sameV s) x).symm,(read s x).2,(read s x).1⟩
  intro hG hLog hγ hdLow
  let X (w : SpaceTime) := Φ w.1 w.2
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  have inverseC₁ : ContDiffOn ℝ 1 Y S := by
    let L₀ := continuousMultilinearCurryFin0 ℝ Space Space
    have h := L₀.toContinuousLinearEquiv.contDiff.comp_contDiffOn (inverseJets 0)
    apply h.congr
    intro w _
    change Y w = L₀ (iteratedFDeriv ℝ 0 (fun x : Space => Y (w.1,x)) w.2)
    rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,L₀.apply_symm_apply]
  obtain ⟨smoothX,smoothY⟩ := closedSlab_particleMaps_contDiffOn_of_velocity hT Φ hvNew Pv
    regular start vSmooth inverseC₁
  have logDist : Real.log g.flow_bound ≤ dLow*(Bphys*G) := calc
    _ ≤ Real.log (g.parameter^dLow) := Real.log_le_log
      (zero_lt_one.trans_le g.flow_bound_lower) g.flow_bound_parameter
    _ = dLow*Real.log g.parameter := Real.log_rpow (zero_lt_two.trans_le g.parameter_lower) _
    _ ≤ _ := mul_le_mul_of_nonneg_left g.parameter_log hdLow
  have actualVelocity : EqOn (Function.uncurry child.flow.v) vNew S := by
    intro w hw
    rw [childFlow]
    exact (congrFun (sameV ⟨w.1,hw.1⟩) w.2).symm
  have actualSpeed : EqOn (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) cNew S := by
    intro w hw
    rw [childFlow]
    exact (congrFun (sameC ⟨w.1,hw.1⟩) w.2).symm
  have actualSound (s : I) (x : Space) : flowSoundField child.flow (s,x) = u s x := by
    rw [childFlow]
    change energyPairMap ((f.ρ s x)⁻¹-1,f.v s x) = _
    rw [(read s x).2,(read s x).1,add_sub_cancel_right]
    rfl
  refine ⟨?_,g.flow_bound,g.flow_bound_lower,logDist,start,
    regular.congr_closed (fun _ _ => rfl) actualVelocity,smoothX,smoothY,
    (fun s x => distortion (s,x) ⟨s.property,mem_univ x⟩),
    fun _ => ⟨⟨Pc.of_eqOn actualSpeed⟩,⟨Pv.of_eqOn actualVelocity⟩⟩⟩
  exact weightedState_of_packet_correction hT hf hR
    ((by decide : 4 ≤ 5+10).trans ((Nat.add_le_add_right hLin 10).trans hb)) hG hLog hγ
    child.flow (sameChild.symm ▸ correction.closedSmooth) base corr (le_self_add.trans joint)
    hGate hPrice (fun s => (hTrace s).trans (Filter.EventuallyEq.of_eq
      (funext fun x => congrArg (fun v : AcousticFibre => conjugatingWeight (5/4) Rcorr x • v)
        (actualSound s x).symm)))

end ChaplyginBlowup.Seed
