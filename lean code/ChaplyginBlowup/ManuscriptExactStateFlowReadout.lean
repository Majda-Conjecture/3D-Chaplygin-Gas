import ChaplyginBlowup.ManuscriptNewtonClosedPhysicalState
import ChaplyginBlowup.ManuscriptExactCorrectionTrialRadius
import ChaplyginBlowup.ManuscriptTrialFlowClosedGeometry

/-! The exact correction re-enters its original physical trial ball.
The resulting closed particle maps belong to this same corrected state. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev Newton TimeSobolev

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 13000000 in
theorem exists_manuscriptExactStateFlow_of_correction_readout
    {T freq a R G γ d D ν Cinv κ₀ Qmax ε C dLow Bphys Cq : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (hG : 1 ≤ G) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 1 ≤ R) (bLin b N : ℕ) (hN : (Cq+γ)*G ≤ (N:ℝ)*Real.log freq)
    (base z : ScaledSoundCorrectionSpace hT.le hf b) (u : Icc (0:ℝ) T → Space → AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let U (y : SpaceTime) := u (projIcc 0 T hT.le y.1) y.2
    let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    ContDiffOn ℝ ∞ U S →
    carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (2*G)) →
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) →
    scaledSoundCorrectionConstraint hT.le hf b z = 0 →
    ManuscriptNewtonTrialNeighborhood hT.le hf d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base →
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) →
    ∃ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace)
      (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
      (Φ : ℝ → Space ≃ₜ Space),
      let X (y : SpaceTime) := Φ y.1 y.2
      let Y (y : SpaceTime) := (Φ y.1).symm y.2
      ContDiff ℝ 2 c ∧ ContDiff ℝ 2 v ∧ ContDiffOn ℝ ∞ v S ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      (∀ (t : I) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) ∧
      EqOn X g.X S ∧ EqOn Y g.Y S ∧ (∀ x, X (0,x) = x) ∧ ClosedSlabFlowRegularity T X v ∧
      (∀ y ∈ S, ‖velocityJacobian X y‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X y‖ ≤ g.flow_bound) ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => Y (t,x))) ∧
      (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => X (y.1,x)) y.2) S) ∧
      (∀ m, ContDiffOn ℝ 1 (fun y : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (y.1,x)) y.2) S) := by
  intro I S U P W hU hBase hZ hConstraint hGeo hRep
  have hEqU (t : I) (x : Space) : U (t,x) = u t x := by
    dsimp only [U]
    rw [projIcc_of_mem hT.le t.property]
  have hu (t : I) : Continuous (u t) := by
    have h := hU.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    change Continuous (fun x : Space => U (t,x)) at h
    rwa [show (fun x : Space => U (t,x)) = u t from funext (hEqU t)] at h
  have hSmall := (manuscriptExactCorrection_rate_le_trialRadius (zero_le_one.trans hG) hγ N hN).2
  have hBall := hZ.trans (ENNReal.ofReal_le_ofReal hSmall)
  obtain ⟨c,v,Bg,hc,hv,⟨Pc⟩,⟨Pv⟩,hField,⟨g⟩⟩ :=
    exists_manuscriptNewtonClosedPhysicalState (Bbase := 2) hT hf hG ha ha' hR bLin b base z u hu
      hBase hBall hConstraint hGeo hRep
  have hVs : ContDiffOn ℝ ∞ v S := by
    have h := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hU
    refine h.congr ?_
    intro w hw
    change v w = (U w).snd
    rcases w with ⟨t,x⟩
    rw [hEqU ⟨t,hw.1⟩ x]
    exact (hField ⟨t,hw.1⟩ x).2
  obtain ⟨Φ,hX,hY,hStart,hReg,_,_,hJac,hFaces,hXj,hYj⟩ := g.exists_same_closed_flow_geometry hT hv Pv
  exact ⟨c,v,Bg,g,Φ,hc,hv,hVs,⟨Pc⟩,⟨Pv⟩,hField,hX,hY,hStart,hReg,hJac,hFaces,hXj,hYj⟩

end ChaplyginBlowup.Acoustic
