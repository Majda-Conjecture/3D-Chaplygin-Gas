import ChaplyginBlowup.PreparedPacketCompleteChildWithHistory
import ChaplyginBlowup.PreparedPacketPhysicalRadialFromPrefix
import ChaplyginBlowup.PreparedPacketPhysicalRadialCommonCost

/-! The radial increment and the earlier-window comparison are both
read from the one prescribed-frequency Newton correction. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight TimeSobolev Sobolev Newton Helmholtz Angle

/-- The actual three-term radial increment, including the original
transported support and the separate mean and correction weight radii. -/
def PreparedPacketSpatialRadialDifference
    (T Tbudget a Rmean Rcorr r A M E : ℝ)
    (cParent cNew : SpaceTime → ℝ) (vParent vNew : SpaceTime → Space) : Prop :=
  let χ := (Iio (2*r)).indicator (fun _ : ℝ => (1:ℝ))
  let b (s : ℝ) := A*χ s+M*radialPowerEnvelope a Rmean s+E*radialPowerEnvelope a Rcorr s
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let budget (G : ℝ → ℝ) := eLpNorm G 1 μ+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm G 4 μ
  let powerCost (R : ℝ) := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
    (ENNReal.ofReal Tbudget)^(3/4:ℝ)*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
  Measurable b ∧ AntitoneOn b (Ioi 0) ∧ (∀ s, 0 ≤ b s) ∧ IntegrableOn b (Ioi 0) ∧
  (∫ s in Ioi (0:ℝ), b s) =
    A*(2*r)+M*(Rmean*(1+(a-1)⁻¹))+E*(Rcorr*(1+(a-1)⁻¹)) ∧
  budget b ≤ ENNReal.ofReal A*(ENNReal.ofReal (2*r)+
    (ENNReal.ofReal Tbudget)^(3/4:ℝ)*(ENNReal.ofReal (2*r))^(1/4:ℝ))+
    ENNReal.ofReal M*powerCost Rmean+ENNReal.ofReal E*powerCost Rcorr ∧
  ∀ (t : Icc (0:ℝ) T) x,
    ‖fderiv ℝ (fun y => cNew (t,y)-cParent (t,y)) x‖+
      ‖fderiv ℝ (fun y => vNew (t,y)-vParent (t,y)) x‖ ≤ b ‖x‖

set_option synthInstance.maxHeartbeats 1200000 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
/-- One full Newton child with the actual unweighted old-window comparison
and radial spatial increment for that same parent and child. -/
abbrev PreparedPacketCompleteChildOnGraphWithComparisons
    {T freq a Rcorr d D ν Cinv κ₀ Qmax ε Csolver : ℝ}
    (G dLow Bphys γ Cq Dq Cflow : ℝ)
    (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (hR : 1 ≤ Rcorr)
    (q bLin b N : ℕ) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b)
    (Z : SpaceTime → SoundState) (S₀ Tbudget Rmean r A M : ℝ)
    (cOld cParent : SpaceTime → ℝ) (vOld vParent : SpaceTime → Space) : Prop :=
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
          (∃ (Bₕ : List Space → Trace S₀ (HilbertSpatialL2 ℝ)) (Vₕ : List Space → Trace S₀ (HilbertSpatialL2 Space)),
            (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Bₕ l t)) ∧
            (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Vₕ l t)) ∧
            (∀ t, (Bₕ [] t : Space → ℝ) =ᵐ[volume] fun x => cNew (t,x)-cOld (t,x)) ∧
            (∀ t, (Vₕ [] t : Space → Space) =ᵐ[volume] fun x => vNew (t,x)-vOld (t,x)) ∧
            ∀ m ≤ q, ‖spatialSobolevTraceSize Bₕ m‖+‖spatialSobolevTraceSize Vₕ m‖ ≤ freq⁻¹) ∧
          PreparedPacketSpatialRadialDifference T Tbudget a Rmean Rcorr r A M (6*bound) cParent cNew vParent vNew

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 60000000 in
/-- Read the three radial terms without changing the selected correction
or the physical fields witnessing the history estimate. -/
theorem exists_preparedPacket_completeChildWithComparisons : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {S₀ T Tbudget a Rmean Rcorr freq Peak ℓ L Afast Dₐ Dφ F U UA : ℝ} {N q bLin b : ℕ}
      {d D ν Cinv κ₀ Qmax ε Csolver G dLow Bphys γ Cq Dq Cflow : ℝ}
      {X normal ampDir vParent : SpaceTime → Space} {K : Set Space} {cParent φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a Rmean N N X normal K (fun z => (vParent z,cParent z)) φ amp
        (fun z => (f z.2 • ampDir z.1,0)))
      (hT : 0 < T) (hf : 1 ≤ freq) (ha : 1 < a) (_ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ Rcorr)
      (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) {cOld : SpaceTime → ℝ} {vOld : SpaceTime → Space}
      (Y : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let r := (ℓ/2)*L
    let Z (z : SpaceTime) := (vParent z,cParent z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
      (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Lf := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
    let Bflow := Lf*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
    let Apart := Afast+(F*Dₐ+10*C*(1+Dφ))*freq⁻¹
    let Mpart := (2*H)*(freq^2)⁻¹
    let Kcost := 5+(3:ℝ)^16+Real.log (7+10*(Lf*N*(1+8*N))+144*C₀*N)
    let cost := Real.exp (Kcost*U)
    1 ≤ Rmean → 1 ≤ q → 0 ≤ Peak → (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
    1 ≤ U → UA ≤ U → Peak ≤ Real.exp U → P.CommonCostBound U UA →
    1+Dφ ≤ Real.exp U → F*Dₐ ≤ Real.exp U →
    0 ≤ L → K ⊆ Metric.closedBall 0 (ℓ/2) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ (t : I) y, ‖X (t,y)‖ ≤ L*‖y‖) → 0 < r →
    ContDiffOn ℝ ∞ cParent S → ContDiffOn ℝ ∞ vParent S → ContDiffOn ℝ ∞ ampDir S →
    ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f → (∀ β, |f β| ≤ F) →
    (∀ z ∈ Si, ‖fderiv ℝ ampDir z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧
      |deriv f (freq*φ z)| *‖ampDir z‖*‖fderiv ℝ φ z‖ ≤ Afast) →
    PreparedPacketCompleteChildOnGraphWithHistory (d := d) (D := D) (ν := ν) (Cinv := Cinv)
      (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
      G dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b N hLin hb Z S₀ cOld vOld →
    (0 < cost ∧ Real.log cost = Kcost*U ∧ Apart ≤ Afast+cost*freq⁻¹ ∧
      Mpart ≤ cost*(freq^2)⁻¹ ∧ 6 ≤ cost) ∧
    PreparedPacketCompleteChildOnGraphWithComparisons (d := d) (D := D) (ν := ν) (Cinv := Cinv)
      (κ₀ := κ₀) (Qmax := Qmax) (ε := ε) (Csolver := Csolver)
      G dLow Bphys γ Cq Dq Cflow hT hf ha hR q bLin b N hLin hb Z S₀ Tbudget Rmean r Apart Mpart
      cOld cParent vOld vParent := by
  obtain ⟨C₀,hC₀,radial⟩ := exists_spatialRadialIncrement_of_correctedPrefix
  refine ⟨C₀,hC₀,?_⟩
  intro S₀ T Tbudget a Rmean Rcorr freq Peak ℓ L Afast Dₐ Dφ F U UA N q bLin b
    d D ν Cinv κ₀ Qmax ε Csolver G dLow Bphys γ Cq Dq Cflow X normal ampDir vParent K cParent φ f amp
    P hT hf ha ha' hR hLin hb cOld vOld Y I S Si r Z Bword Lf Bflow C H Apart Mpart Kcost cost
    hRmean hq hPeak hAmp hU hUA hPeakU hCost hPhaseCost hAmpCost hL hK hXY hDist hr
    hcParent hvParent hAmpDir hφ hfSmooth hF hWave result
  obtain ⟨hPos,hLog,hApart,hMpart,hSixCost⟩ := P.physicalRadialCoefficient_le_of_commonCost
    hU hUA hPeak hPeakU hC₀.le hCost hPhaseCost hAmpCost
  refine ⟨⟨hPos,hLog,add_le_add le_rfl (mul_le_mul_of_nonneg_right hApart (by positivity)),
    mul_le_mul_of_nonneg_right hMpart (by positivity),hSixCost⟩,?_⟩
  obtain ⟨base,vA,cA,hvA,hcA,hApprox,hPcA,hPvA,hBase,hBaseRef,hCarleman,hTrial,tail⟩ := result
  obtain ⟨z,u,Uarr,ζ,hSolves,hDensity,hInitial,hParity,hState,hSix,hOrder,hCq,hCon,hCorrG,hCorr,hZero,hTrace,
    hu,hTimeCorr,hDiff,hRep,hWeak,hNorm,hPoint,hInitialVel,physical⟩ := tail
  obtain ⟨cNew,vNew,Bg,g,Φ,hcNew,hvNew,hNewSmooth,hPcNew,hPvNew,hPhysical,hX,hY,hX0,hODE,hJac,hSmooth,
    hFwd,hBwd,hAllFlow,hHistory⟩ := physical
  have hLeading (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (x : Space) (_ : ‖x‖ ≤ r) :
      let z : SpaceTime := (t,x)
      DifferentiableAt ℝ ampDir z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
      ‖fderiv ℝ ampDir z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
      |deriv f (freq*φ z)| *‖ampDir z‖*‖fderiv ℝ φ z‖ ≤ Afast := by
    let z : SpaceTime := (t,x)
    have hz : z ∈ Si := ⟨ht,mem_univ x⟩
    have openSi : IsOpen Si := isOpen_Ioo.prod isOpen_univ
    have sub : Si ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
    have near := Filter.mem_of_superset (openSi.mem_nhds hz) sub
    obtain ⟨ha₀,hφ₀,hFast⟩ := hWave z hz
    exact ⟨(hAmpDir.contDiffAt near).differentiableAt (by simp),
      (hφ.contDiffAt near).differentiableAt (by simp),hfSmooth.differentiable (by simp) _,
      ha₀,hφ₀,hF _,hFast⟩
  have hRadial := @radial T Tbudget a Rmean Rcorr ℓ L Peak freq Afast Dₐ Dφ F Dq N q
    hT ha ha' hRmean (zero_lt_one.trans_le hR) hf ((by decide : 2 ≤ 6).trans hSix) hq hPeak
    X normal ampDir vParent K cParent φ f amp P hAmp Y hL hK hXY hDist hr cA vA u ζ cNew vNew
    hPhysical hDiff hPoint (hcA.contDiffOn.of_le (by simp)) (hvA.contDiffOn.of_le (by simp))
    (hcParent.of_le (by simp)) (hvParent.of_le (by simp)) (hu.of_le (by simp)) hApprox hLeading
  exact ⟨base,vA,cA,hvA,hcA,hApprox,hPcA,hPvA,hBase,hBaseRef,hCarleman,hTrial,
    z,u,Uarr,ζ,hSolves,hDensity,hInitial,hParity,hState,hSix,hOrder,hCq,hCon,hCorrG,hCorr,hZero,hTrace,
    hu,hTimeCorr,hDiff,hRep,hWeak,hNorm,hPoint,hInitialVel,cNew,vNew,Bg,g,Φ,hcNew,hvNew,hNewSmooth,hPcNew,hPvNew,
    hPhysical,hX,hY,hX0,hODE,hJac,hSmooth,hFwd,hBwd,hAllFlow,hHistory,hRadial⟩

/-- At the prescribed frequency, one fourth-root bound pays the actual
slow inner term, the mean tail, and the separate exact correction tail. -/
theorem preparedPacket_comparisonRemainders_le_at_quarter_frequency
    {freq Dq Kcost U Afast Apart Mpart : ℝ} {N : ℕ}
    (hf : 1 ≤ freq) (hOrder : Dq+2 ≤ (N:ℝ)) (hPay : 4*Kcost*U ≤ Real.log freq)
    (hApart : Apart ≤ Afast+Real.exp (Kcost*U)*freq⁻¹)
    (hMpart : Mpart ≤ Real.exp (Kcost*U)*(freq^2)⁻¹) (hSix : 6 ≤ Real.exp (Kcost*U)) :
    let Y := Real.exp (Real.log freq/4)
    Apart ≤ Afast+Y*freq⁻¹ ∧ Mpart ≤ Y*(freq^2)⁻¹ ∧
      6*freq^(-(N:ℝ)+Dq) ≤ Y*(freq^2)⁻¹ := by
  intro Y
  have hf₀ := zero_le_one.trans hf
  have paid : Real.exp (Kcost*U) ≤ Y := Real.exp_le_exp.mpr (by linarith only [hPay])
  have hc : freq^(-(N:ℝ)+Dq) ≤ (freq^2)⁻¹ := calc
    _ ≤ freq^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hf (by linarith only [hOrder])
    _ = _ := by rw [Real.rpow_neg hf₀,Real.rpow_ofNat]
  exact ⟨hApart.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right paid (inv_nonneg.mpr hf₀))),
    hMpart.trans (mul_le_mul_of_nonneg_right paid (inv_nonneg.mpr (sq_nonneg _))),
    mul_le_mul (hSix.trans paid) hc (Real.rpow_nonneg hf₀ _) (Real.exp_nonneg _)⟩

end ChaplyginBlowup.Acoustic
