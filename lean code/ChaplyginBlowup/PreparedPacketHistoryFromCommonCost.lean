import ChaplyginBlowup.PreparedPacketHistoryCommonCost

/-! Pay the genuine old-window terms using the common finite-prefix cost,
and retain the very same Newton correction on the old interval. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev Sobolev

set_option maxHeartbeats 18000000 in
theorem ClosedSoundProfilePrefix.exists_exactHistory_of_commonCost_and_frequency
    {S Told T a Rmean Rcorr G D freq α loss Ucost Ugrad Ξ Lhist : ℝ} {N : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a Rmean N N X normal K old φ amp lead)
    (hUcost : 1 ≤ Ucost) (hUgrad : Ugrad ≤ Ucost) (hCommon : P.CommonCostBound Ucost Ugrad)
    (hGcost : G ≤ Real.exp Ucost) (hDcost : D ≤ Real.exp Ucost)
    {hT : 0 < T} {hOld : 0 < Told} (hS : 0 ≤ S) (hST : S ≤ T) (hSOld : S ≤ Told)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ Rcorr) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hf : 4 ≤ freq) (hα : 0 < α) (q : ℕ) (hCutoff : loss+4 ≤ (N:ℝ))
    {vOld v : SpaceTime → Space} {cOld c : SpaceTime → ℝ}
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (PcOld : ClosedBackgroundSobolevPath hOld cOld 1) (PvOld : ClosedBackgroundSobolevPath hOld vOld 0)
    (updated : Icc (0:ℝ) T → Space → AcousticFibre)
    (ζ : ℝ → Space → AcousticFibre)
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    let I := Icc (0:ℝ) S
    let j (t : I) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    let V (w : SpaceTime) := ∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i w+P.oscillation i (w,freq*φ w))
    let M := (2:ℝ)^(q+1)*(2:ℝ)^q
    let W := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    let approx (t : Icc (0:ℝ) T) (x : Space) := soundPerturbation v c (t,x)
    let prev (t : I) (x : Space) := soundPerturbation vOld cOld (t,x)
    EqOn (fun w => (v w,c w)) (fun w => old w+V w) (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
    EqOn (fun w => (vOld w,cOld w)) old (I ×ˢ (univ : Set Space)) →
    (∀ t : I, amp (j t) = α) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => φ (t,x))) →
    (∀ (t : I) n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n P.A G) →
    (∀ (t : Icc (0:ℝ) T) x, ζ t x = updated t x-approx t x) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a Rcorr x • ζ t x) →
    let F := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))
    let shift := (q:ℝ)+(q.factorial:ℝ)^2+(q:ℝ)^16
    let κ := F+6+(2:ℝ)^15+shift*(21+(2:ℝ)^15)+(N:ℝ)+M*(2:ℝ)^q
    let histCost := κ*Ucost
    histCost ≤ Lhist*Ξ →
    Real.log α+((q:ℝ)+2)*Real.log freq ≤ -(Lhist*Ξ) →
    histCost ≤ (1/4:ℝ)*Real.log freq →
    angularFourierFactor*‖spatialSobolevTraceSize U q‖ ≤ freq^(-(N:ℝ)+loss) →
    M*W/angularFourierFactor ≤ freq →
    ∃ (Bₕ : List Space → Trace S (HilbertSpatialL2 ℝ)) (Vₕ : List Space → Trace S (HilbertSpatialL2 Space)),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Bₕ l t)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Vₕ l t)) ∧
      (∀ t, (Bₕ [] t : Space → ℝ) =ᵐ[volume] fun x => (updated (j t) x-prev t x).fst) ∧
      (∀ t, (Vₕ [] t : Space → Space) =ᵐ[volume] fun x => (updated (j t) x-prev t x).snd) ∧
      ∀ m ≤ q, ‖spatialSobolevTraceSize Bₕ m‖+‖spatialSobolevTraceSize Vₕ m‖ ≤ freq⁻¹ := by
  intro I j V M W approx prev hApprox hPrev hAmp hPhase hGeo hDifference hRep
    F shift κ histCost hCost hAlpha hCostLog hError hFreq
  have hBudget := @ClosedSoundProfilePrefix.historyCosts_le_exp_of_commonCost T a Rmean Ucost Ugrad G D N
    X normal K old φ amp lead P hUcost hUgrad hCommon hD hGcost hDcost q
  have hLeadingLog : histCost+Real.log α+(q:ℝ)*Real.log freq ≤ -2*Real.log freq := by
    nlinarith only [hCost,hAlpha]
  have readHistory := @ClosedSoundProfilePrefix.exists_exactHistory_of_completedPrefix
    S Told T a Rmean Rcorr G D freq α loss histCost N X normal K old φ amp lead P hT hOld hS hST hSOld
    ha ha' hR hG hD hf hα q hCutoff vOld v cOld c Pc Pv PcOld PvOld updated ζ U hU
  exact readHistory hApprox hPrev hAmp hPhase hGeo hDifference hRep hBudget.1 hBudget.2
    hLeadingLog hCostLog hError hFreq

end ChaplyginBlowup.Acoustic
