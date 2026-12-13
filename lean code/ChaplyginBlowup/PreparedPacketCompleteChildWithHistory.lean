import ChaplyginBlowup.PreparedPacketCompleteChildFromCommonCost
import ChaplyginBlowup.PreparedPacketCorrectedPhysicalHistory

/-! The exact-child theorem and the earlier-window estimate use one
correction and one pair of physical representatives. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight TimeSobolev Sobolev Newton Helmholtz Angle

/-- The history budget includes the spatial phase derivative before the
frequency is used. -/
def preparedPacket_historyCoefficient (q N : ℕ) : ℝ :=
  let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let F := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))
  let M := (2:ℝ)^(q+1)*(2:ℝ)^q
  let shift := (q:ℝ)+(q.factorial:ℝ)^2+(q:ℝ)^16
  let κ := F+6+(2:ℝ)^15+shift*(21+(2:ℝ)^15)+(N:ℝ)+M*(2:ℝ)^q
  κ*(2+‖toCov‖)

set_option synthInstance.maxHeartbeats 1200000 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
/-- The exact child on the original finite graph, with the unweighted
velocity and sound difference on its overlap with the parent's time slab. -/
abbrev PreparedPacketCompleteChildOnGraphWithHistory
    {T freq a Rcorr d D ν Cinv κ₀ Qmax ε Csolver : ℝ}
    (G dLow Bphys γ Cq Dq Cflow : ℝ)
    (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (hR : 1 ≤ Rcorr)
    (q bLin b N : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (Z : SpaceTime → SoundState) (S₀ : ℝ)
    (cOld : SpaceTime → ℝ) (vOld : SpaceTime → Space) : Prop :=
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let p := zero_lt_one.trans_le hf
    let baseTrace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
    let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
    let Aop := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
    let Bop := weightedSoundBilinear hT.le p (zero_le_one.trans ha.le) (zero_lt_one.trans_le hR) b
      ((show 2 ≤ 5+10 by decide).trans ((Nat.add_le_add_right hLin 10).trans hb))
    ∃ (base : ScaledSoundCorrectionSpace hT.le p b) (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) Z S ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      (∀ t : I, (baseTrace base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a Rcorr x • soundPerturbation v c (t,x)) ∧
      baseTrace base = soundTraceReflection T (baseTrace base) ∧
      carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*
        carlemanOrderNorm G freq readout (angularFourierFactor • (Aop base+Bop base base)) ≤
          ENNReal.ofReal (Real.exp (2*G)) ∧
      ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε Csolver
        dLow Bphys G a Rcorr γ bLin b base ∧
      let u₀ (t : I) (x : Space) := soundPerturbation v c (t,x)
      ∃ (z : ScaledSoundCorrectionSpace hT.le p b) (u : Icc (0:ℝ) T → Space → AcousticFibre)
        (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
        let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
          fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
        let bound := freq^(-(N:ℝ)+Dq)
        SolvesOn flow T ∧
        (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
        (∀ x, (u (leftEndpoint hT.le) x).fst = (u₀ (leftEndpoint hT.le) x).fst) ∧
        (∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x) ∧
        (∀ (t : Icc (0:ℝ) T) x, d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
          ‖(u t x).snd‖ ≤ ν*((u t x).fst+1)) ∧
        6 ≤ N ∧ Dq+(q:ℝ)+20 ≤ N ∧ 2*Cq+4 ≤ (N:ℝ) ∧ (Cq+γ)*G ≤ (N:ℝ)*Real.log freq ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤
          ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤ ENNReal.ofReal bound ∧
        scaledSoundCorrectionConstraint hT.le p b z = 0 ∧
        (∀ t, (baseTrace (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • u t x) ∧
        ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
          (Icc 0 T ×ˢ (univ : Set Space)) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
        (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-u₀ t x) ∧
        (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => conjugatingWeight a Rcorr x • ζ i t x) ∧
        (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) ∧
        (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
        (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a Rcorr x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound) ∧
        (∃ V : List Space → Trace T (HilbertSpatialL2 Space),
          (∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
          (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (u t x).snd-(u₀ t x).snd) ∧
          ∀ m ≤ q, ‖spatialSobolevTraceSize V m (leftEndpoint hT.le)‖ ≤
            (((2:ℝ)^(q+1)*((2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)))/angularFourierFactor)*bound) ∧
        ∃ (cNew : SpaceTime → ℝ) (vNew : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
          (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε Csolver dLow Bphys G a Rcorr bLin cNew vNew Bg)
          (Φ : ℝ → Space ≃ₜ Space),
          let I := Icc (0:ℝ) T
          let S := I ×ˢ (univ : Set Space)
          let X (y : SpaceTime) := Φ y.1 y.2
          let Y (y : SpaceTime) := (Φ y.1).symm y.2
          ContDiff ℝ 2 cNew ∧ ContDiff ℝ 2 vNew ∧ ContDiffOn ℝ ∞ vNew S ∧
          Nonempty (ClosedBackgroundSobolevPath hT cNew 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT vNew 0) ∧
          (∀ (t : I) x, cNew (t,x) = (u t x).fst+1 ∧ vNew (t,x) = (u t x).snd) ∧
          EqOn X g.X S ∧ EqOn Y g.Y S ∧ (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X vNew ∧
          (∀ y ∈ S, ‖velocityJacobian X y‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X y‖ ≤ g.flow_bound) ∧
          (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
          (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => X (y.1,x)) y.2) S) ∧
          (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (y.1,x)) y.2) S) ∧
          ExactPacketWeightedFlowClass a Rcorr G Cflow Φ vNew u ∧
          ∃ (Bₕ : List Space → Trace S₀ (HilbertSpatialL2 ℝ)) (Vₕ : List Space → Trace S₀ (HilbertSpatialL2 Space)),
            (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Bₕ l t)) ∧
            (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Vₕ l t)) ∧
            (∀ t, (Bₕ [] t : Space → ℝ) =ᵐ[volume] fun x => cNew (t,x)-cOld (t,x)) ∧
            (∀ t, (Vₕ [] t : Space → Space) =ᵐ[volume] fun x => vNew (t,x)-vOld (t,x)) ∧
            ∀ m ≤ q, ‖spatialSobolevTraceSize Bₕ m‖+‖spatialSobolevTraceSize Vₕ m‖ ≤ freq⁻¹

set_option synthInstance.maxHeartbeats 1500000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 55000000 in
/-- Attach the earlier-window estimate to the child already selected by
Newton. The initial trace, later flow and correction are retained. -/
theorem PreparedPacketCompleteChildOnGraph.with_exactPhysicalHistory
    {S₀ Told T a Rmean Rcorr freq α U UA Ξ Lhist : ℝ} {N q bLin b : ℕ}
    {d D ν Cinv κ₀ Qmax ε Csolver G dLow Bphys γ Cq Dq Cflow : ℝ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a Rmean N N X normal K old φ amp lead)
    (hU : 1 ≤ U) (hUA : UA ≤ U) (hCommon : P.CommonCostBound U UA)
    (hT : 0 < T) (hOld : 0 < Told) (hS : 0 ≤ S₀) (hST : S₀ ≤ T) (hSOld : S₀ ≤ Told)
    (hf : 1 ≤ freq) (hf₄ : 4 ≤ freq) (ha : 1 < a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ Rcorr)
    (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hα : 0 < α)
    {cOld : SpaceTime → ℝ} {vOld : SpaceTime → Space}
    (PcOld : ClosedBackgroundSobolevPath hOld cOld 1) (PvOld : ClosedBackgroundSobolevPath hOld vOld 0)
    (ψ : SpaceTime → ℝ) (B Hψ : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hHψ : ∀ j, 0 ≤ Hψ j)
    (hB₀ : B 0 ≤ Real.exp U) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let I₀ := Icc (0:ℝ) S₀
    let j (t : I₀) : I := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    let Z (w : SpaceTime) := old w+∑ i ∈ Icc 1 N, (freq⁻¹)^i •
      (P.mean i w+P.oscillation i (phaseGraph freq φ w))
    let historyCost := preparedPacket_historyCoefficient q N*U
    EqOn (fun w => (vOld w,cOld w)) old (I₀ ×ˢ (univ : Set Space)) →
    (∀ t : I₀, amp (j t) = α) →
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ψ S →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ S z (1,0)) ψ S →
    ProfileTotalJetBound T normal 2 0 P.A P.r B → ProfileTotalJetBound T ψ 2 0 P.A P.r Hψ →
    historyCost ≤ Lhist*Ξ → Real.log α+((q:ℝ)+2)*Real.log freq ≤ -(Lhist*Ξ) →
    historyCost ≤ (1/4:ℝ)*Real.log freq →
    ((2:ℝ)^(q+1)*(2:ℝ)^q)*((2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3))/angularFourierFactor ≤ freq →
    PreparedPacketCompleteChildOnGraph (d := d) (D := D) (ν := ν) (Cinv := Cinv)
      (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
      G dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b N hLin hb Z →
    PreparedPacketCompleteChildOnGraphWithHistory (d := d) (D := D) (ν := ν) (Cinv := Cinv)
      (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
      G dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b N hLin hb Z S₀ cOld vOld := by
  intro I S I₀ j Z historyCost hPrev hAmp hφ hNormal hψ hGrad hTime hNormalJet hψJet hHist hAlpha hHistFreq hFourier result
  obtain ⟨base,vA,cA,hvA,hcA,hApprox,⟨PcA⟩,⟨PvA⟩,hBase,hBaseRef,hCarleman,hTrial,tail⟩ := result
  obtain ⟨z,u,Uarr,ζ,hSolves,hDensity,hInitial,hParity,hState,hSix,hOrder,hCq,hCon,hCorrG,hCorr,hZero,hTrace,
    hu,hTimeCorr,hDiff,hRep,hWeak,hNorm,hPoint,hInitialVel,physical⟩ := tail
  obtain ⟨cNew,vNew,Bg,g,Φ,hcNew,hvNew,hNewSmooth,hPcNew,hPvNew,hPhysical,hX,hY,hX0,hODE,hJac,hSmooth,
    hFwd,hBwd,hFlow⟩ := physical
  let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let Uhist := (2+‖toCov‖)*U
  have hUle : U ≤ Uhist := le_mul_of_one_le_left (zero_le_one.trans hU)
    (by linarith only [norm_nonneg toCov])
  have hPhase := (preparedPacket_phaseMargins_of_closedJets hT P.exponent_nonneg P.radius_one_le hU
    ((le_add_of_nonneg_left zero_le_one).trans (hCommon.1.trans hUA)) hCommon.2.1
    B Hψ hB hHψ hB₀ hφ hNormal hψ hGrad hTime hNormalJet hψJet).2.1.2
  have hHistory := P.exists_exactPhysicalHistory_of_commonCost (Ξ := Ξ) (Lhist := Lhist)
    (Ucost := Uhist) (Ugrad := UA) (hU.trans hUle) (hUA.trans hUle) (hCommon.mono hUle le_rfl)
    hS hST hSOld (zero_le_one.trans ha.le) ha' hR hf₄ hα q hOrder PcA PvA PcOld PvOld
    u ζ Uarr hWeak hDiff hRep hNorm hPhysical ψ B Hψ hB hHψ
    hApprox hPrev hAmp hφ hNormal hψ hGrad hTime hNormalJet hψJet hPhase
    (by simpa only [historyCost,preparedPacket_historyCoefficient,Uhist,mul_assoc] using hHist)
    hAlpha (by simpa only [historyCost,preparedPacket_historyCoefficient,Uhist,mul_assoc] using hHistFreq) hFourier
  exact ⟨base,vA,cA,hvA,hcA,hApprox,⟨PcA⟩,⟨PvA⟩,hBase,hBaseRef,hCarleman,hTrial,
    z,u,Uarr,ζ,hSolves,hDensity,hInitial,hParity,hState,hSix,hOrder,hCq,hCon,hCorrG,hCorr,hZero,hTrace,
    hu,hTimeCorr,hDiff,hRep,hWeak,hNorm,hPoint,hInitialVel,cNew,vNew,Bg,g,Φ,hcNew,hvNew,hNewSmooth,hPcNew,hPvNew,
    hPhysical,hX,hY,hX0,hODE,hJac,hSmooth,hFwd,hBwd,hFlow,hHistory⟩

end ChaplyginBlowup.Acoustic
