import ChaplyginBlowup.ExactOuterUpdateFromCorrectedPacket

/-! Assemble the genuine second-layer update from the one closed graph
correction that supplies the history, radial, and center bounds. -/

noncomputable section
open Set MeasureTheory InnerProductSpace EulerPacketNormalizedPrimary
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Sobolev EulerPacketMovingFrame

set_option synthInstance.maxHeartbeats 1400000 in
set_option maxRecDepth 21000 in
set_option maxHeartbeats 65000000 in
theorem exists_second_outer_layer_update_of_same_corrected_graph
    {μ z Bcap Tbudget δ Rmean Rcorr r A M Q ηangle α : ℝ}
    {q bLin b N : ℕ} {parent : ExactOuterLayer μ z 1}
    (hμ : 0 < μ) (hq : 1 ≤ q) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hR : 1 ≤ Rcorr)
    (hT : 0 < parent.nextPacketStop) (hOld : parent.target ≤ parent.nextPacketStop)
    (hTarget : parent.nextPacketTarget ∈ Icc (0:ℝ) parent.nextPacketStop)
    (hP : ‖μ⁻¹ • fderiv ℝ (parent.flow.v parent.nextPacketTarget) 0‖ ≤ Bcap*outerShearSize z 1)
    {G dLow Bphys γ Cq Dq Cflow Cinv κ₀ Qmax ε Csolver : ℝ}
    {Z : SpaceTime → SoundState} {cParent : SpaceTime → ℝ} {vParent : SpaceTime → Space}
    (φ : SpaceTime → ℝ) (a : SpaceTime → Space)
    {Label : Type*} {Dgeom : PhysicalGeometryData Label} {F F₁ W W₁ : ℝ → ℝ}
    (geometry : PhysicalGeometryConclusion Dgeom F F₁ W W₁) (hz : 1 ≤ z) :
    let T := parent.nextPacketStop
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let t : I := ⟨parent.nextPacketTarget,hTarget⟩
    let freq := outerLayerFrequency z 1
    let Cfast := 2*(64*Real.exp 6+1)
    let cost := outerLayerRadialCost (5*(Cfast+3)) z 1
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
    Dgeom.nextCoupling ∈ Icc (1/2) 2 → Dgeom.nextTilt*(outerFrameScale z 2)^2 ∈ Icc (1/2) 2 →
    ContDiffOn ℝ ∞ Z S → 4 ≤ Q → Q^4 = freq → μ⁻¹ ≤ Q → 0 < ηangle → ηangle ≤ 1 →
    (∀ s : I, φ (s,0) = 0) →
    (∀ s : I, HasFDerivAt (fun x => φ (s,x)) (innerSL ℝ (m s)) 0) →
    (∀ s : I, a (s,0) = (μ*α) • amp s) →
    α*(‖m t‖*‖amp t‖)/ηangle = outerShearSize z 2 →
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
    ∃ (child : ExactOuterLayer μ z 2)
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
      ExactPacketWeightedFlowClass (5/4) Rcorr G Cflow Φ vNew u := by
  intro T I S t freq Cfast cost err Benv νr cOld vOld hf m amp p qDir B
    rayTime rayMatrix rayNormal rayAmp hκ hβ smoothZ hQ hFreq hMach hAngle hAngle₁ hPhaseZero hDPhase hAmp hHeight hFinite result radialRead
  obtain ⟨child,correction,step,same,time,normal,direction,envelope,anti,meas,small,Φ,v,u,agree,flow,_⟩ :=
    exists_outer_layer_update_of_same_corrected_graph (n := 1) (Z := Z)
      (ηangle := ηangle) (α := α) hμ hq hLin hb hR hT hOld hTarget hP φ a geometry hz hf m amp
      rayTime rayMatrix rayNormal rayAmp hκ hβ smoothZ hQ hFreq hMach hAngle hAngle₁
      hPhaseZero hDPhase hAmp hHeight hFinite result radialRead
  exact ⟨child,correction,step,same,time,normal,direction,envelope,anti,meas,small,Φ,v,u,agree,flow⟩

end ChaplyginBlowup.Seed
