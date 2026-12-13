import ChaplyginBlowup.ManuscriptExactPacketWithRadialAllowance
import ChaplyginBlowup.PreparedPacketExactWithFlowClasses

/-! Keep the full weighted classes of the precise particle maps returned
with the initial traces and original radial reserve. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 950000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
/-- The physical estimate shared by the uniform and fixed-order forms. -/
abbrev ManuscriptExactPacketInitialRadialAndFlowEstimate {d D ν Cinv κ₀ Qmax : ℝ}
    (q bLin b : ℕ) (hb : bLin+10 ≤ b)
    (dLow Bphys γ εsolver C Cq Dq Cflow : ℝ) (Nmin : ℕ) : Prop :=
  ∀ {T a R freq ε : ℝ} (hT : 0 < T) (hf₂ : 2 ≤ freq),
  let G := 1+Real.log freq
  let hf : 1 ≤ freq := one_le_two.trans hf₂
  ε ≤ εsolver → (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) → T ≤ R →
  ∀ N : ℕ, Nmin ≤ N →
  let p := zero_lt_one.trans_le hf
  let E := ScaledSoundCorrectionSpace hT.le p b
  let F := Trace T EnergySpace
  let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] E :=
    lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
  let Q (m : ℕ) : ScaledSoundSourceSpace hT.le p (b+m) →L[ℝ] F :=
    scaledSoundSourceNewtonReadout hT.le p (b+m)
  let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
  let A := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
  let B := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hR) b (by omega)
  let AL : E →L[ℝ] F := angularFourierFactor • A
  let BB : E →L[ℝ] E →L[ℝ] F := angularFourierFactor • B
  ∀ (base : E) (u₀ : Icc (0:ℝ) T → Space → AcousticFibre),
  (∀ t, Continuous (u₀ t)) →
  (∀ t, (W base t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u₀ t x) →
  W base = soundTraceReflection T (W base) →
  carlemanOrderNorm G freq P base+ENNReal.ofReal (freq^N)*
    carlemanOrderNorm G freq Q (AL base+BB base base) ≤ ENNReal.ofReal (Real.exp (2*G)) →
  ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base →
  ∃ (z : E) (u : Icc (0:ℝ) T → Space → AcousticFibre)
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
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤
      ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ∧
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal bound ∧
    scaledSoundCorrectionConstraint hT.le p b z = 0 ∧
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) ∧
    ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
      (Icc 0 T ×ˢ (univ : Set Space)) ∧
    (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
    (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-u₀ t x) ∧
    (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • ζ i t x) ∧
    (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) ∧
    (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
    (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound) ∧
    (∃ V : List Space → Trace T (HilbertSpatialL2 Space),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => (u t x).snd-(u₀ t x).snd) ∧
      ∀ m ≤ q, ‖spatialSobolevTraceSize V m (leftEndpoint hT.le)‖ ≤
        (((2:ℝ)^(q+1)*((2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)))/angularFourierFactor)*bound) ∧
    ∃ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
      (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
      (Φ : ℝ → Space ≃ₜ Space),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (y : SpaceTime) := Φ y.1 y.2
      let Y (y : SpaceTime) := (Φ y.1).symm y.2
      ContDiff ℝ 2 c ∧ ContDiff ℝ 2 v ∧ ContDiffOn ℝ ∞ v S ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      (∀ (t : I) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) ∧
      EqOn X g.X S ∧ EqOn Y g.Y S ∧ (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X v ∧
      (∀ y ∈ S, ‖velocityJacobian X y‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X y‖ ≤ g.flow_bound) ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
      (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => X (y.1,x)) y.2) S) ∧
      (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (y.1,x)) y.2) S) ∧
      ExactPacketWeightedFlowClass a R G Cflow Φ v u

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 950000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
/-- The radial allowance and low inverse constant depend only on the fixed
low data. The retained orders and high Newton budgets are chosen afterward. -/
theorem exists_manuscriptExactPacketStateFlow_with_initialRadialAndFlowClasses_at_frequency_uniformLowConstants
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (hdLow : 1 ≤ dLow) :
    ∃ εsolver C : ℝ, 0 < εsolver ∧ 0 < C ∧
    ∀ (q b : ℕ) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) {Bphys γ : ℝ}, 0 ≤ Bphys → 0 ≤ γ →
      ∃ (Cq Dq Cflow : ℝ) (Nmin : ℕ), 0 < Cq ∧ 1 ≤ Cflow ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
      ManuscriptExactPacketInitialRadialAndFlowEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hb dLow Bphys γ εsolver C Cq Dq Cflow Nmin := by
  obtain ⟨εsolver,C,hεsolver,hC,pick⟩ :=
    exists_manuscriptExactPacketStateFlow_with_radialAllowance_at_frequency_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  refine ⟨εsolver,C,hεsolver,hC,?_⟩
  intro q b hb hq Bphys γ hBphys hγ
  obtain ⟨Cq,Dq,Nmin,hCq,hDq,hCut,solve⟩ := pick q b hb hq (Bphys := Bphys) hγ
  have flowFamily := @exists_manuscriptExactFlow_physicalClasses_of_packet_accuracy dLow Bphys
    (zero_le_one.trans hdLow) hBphys
  obtain ⟨Cflow,hCflow,read⟩ := flowFamily
  refine ⟨Cq,Dq,Cflow,Nmin,hCq,hCflow,hDq,hCut,?_⟩
  unfold ManuscriptExactPacketInitialRadialAndFlowEstimate
  intro T a R freq ε hT hf₂ G hf hε ha ha' hR hTR N hN p E F P Q W A B AL BB base u₀ hu₀ hRep hReflect
    hGauge hTrial
  have solved := @solve T a R freq ε hT hf₂ hε ha ha' hR hTR N hN base u₀ hu₀ hRep hReflect
  have exactChild := solved hGauge hTrial
  obtain ⟨z,u,U,ζ,hSol,hInit,hInitSound,hParity,hRange,hSix,hGap,hHistory,hGate,hNorm,hAccuracy,hConstraint,
    hActual,hSmooth,hTime,hDifference,hJet,hWeak,hSob,hPoint,hVTrace,hGeometry⟩ := exactChild
  obtain ⟨c,v,Bg,g,Φ,hc,hv,hvS,hPc,hPv,hField,hX,hY,hZero,hFlow,hJac,hFaces,hXj,hYj⟩ := hGeometry
  obtain ⟨Pv⟩ := hPv
  have hLog : 0 ≤ Real.log freq := Real.log_nonneg hf
  have hG : 1 ≤ G := le_add_of_nonneg_right hLog
  have hLogG : Real.log freq ≤ G := le_add_of_nonneg_left zero_le_one
  have hb₄ : 4 ≤ b := by omega
  have hDqN : Dq ≤ (N:ℝ) := by
    have hq₀ : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
    linarith only [hGap,hq₀]
  have hBase : carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (2*G)) := le_self_add.trans hGauge
  have classes : ExactPacketWeightedFlowClass a R G Cflow Φ v u := by
    unfold ExactPacketWeightedFlowClass
    have readHere := @read T freq a R G d D ν Cinv κ₀ Qmax ε C hT hf ha ha' hR hTR hG hLogG
      hd hD hν hSub bLin b hb₄
    have readChild := @readHere c v Bg g Φ base z u hc hv hvS Pv hSmooth hField hActual hBase N Dq
    exact readChild hDqN hAccuracy hFlow hZero hJac hFaces hYj
  refine ⟨z,u,U,ζ,hSol,hInit,hInitSound,hParity,hRange,hSix,hGap,hHistory,hGate,hNorm,hAccuracy,hConstraint,
    hActual,hSmooth,hTime,hDifference,hJet,hWeak,hSob,hPoint,hVTrace,?_⟩
  exact ⟨c,v,Bg,g,Φ,hc,hv,hvS,hPc,⟨Pv⟩,hField,hX,hY,hZero,hFlow,hJac,hFaces,hXj,hYj,classes⟩

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 950000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
theorem exists_manuscriptExactPacketStateFlow_with_initialRadialAndFlowClasses_at_frequency
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (q bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (dLow : ℝ) (hdLow : 1 ≤ dLow) {Bphys γ : ℝ} (hBphys : 0 ≤ Bphys) (hγ : 0 ≤ γ) :
    ∃ (εsolver C Cq Dq Cflow : ℝ) (Nmin : ℕ), 0 < εsolver ∧ 0 < C ∧ 0 < Cq ∧ 1 ≤ Cflow ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
      ManuscriptExactPacketInitialRadialAndFlowEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hb dLow Bphys γ εsolver C Cq Dq Cflow Nmin := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptExactPacketStateFlow_with_initialRadialAndFlowClasses_at_frequency_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  obtain ⟨Cq,Dq,Cflow,Nmin,hCq,hCflow,hDq,hCut,step⟩ := pick q b hb hq (Bphys := Bphys) hBphys hγ
  exact ⟨ε,C,Cq,Dq,Cflow,Nmin,hε,hC,hCq,hCflow,hDq,hCut,step⟩

end ChaplyginBlowup.Acoustic
