import ChaplyginBlowup.PreparedPacketHistoryFromCommonCost
import ChaplyginBlowup.ExactPacketPhaseGraphTimeWords

/-! Read the unweighted old-window estimate from the actual finite sum
and the same physical child supplied by the packet correction. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev Sobolev

set_option maxHeartbeats 20000000 in
/-- Use the actual phase words of the completed prefix and the zeroth
time trace of the selected Newton correction. The resulting history is
the difference of the physical sound speeds and velocities. -/
theorem ClosedSoundProfilePrefix.exists_exactPhysicalHistory_of_commonCost
    {S Told T a Rmean Rcorr freq α Dq Ucost Ugrad Ξ Lhist : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a Rmean N N X normal K old φ amp lead)
    (hUcost : 1 ≤ Ucost) (hUgrad : Ugrad ≤ Ucost) (hCommon : P.CommonCostBound Ucost Ugrad)
    {hT : 0 < T} {hOld : 0 < Told} (hS : 0 ≤ S) (hST : S ≤ T) (hSOld : S ≤ Told)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ Rcorr) (hf : 4 ≤ freq) (hα : 0 < α)
    (q : ℕ) (hOrder : Dq+(q:ℝ)+20 ≤ N)
    {vOld vA vNew : SpaceTime → Space} {cOld cA cNew : SpaceTime → ℝ}
    (PcA : ClosedBackgroundSobolevPath hT cA 1) (PvA : ClosedBackgroundSobolevPath hT vA 0)
    (PcOld : ClosedBackgroundSobolevPath hOld cOld 1) (PvOld : ClosedBackgroundSobolevPath hOld vOld 0)
    (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (ζ : Fin 3 → ℝ → Space → AcousticFibre) (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i n t, HasSpatialWeakDerivativesTo n (fun l => U i l t))
    (hDifference : ∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-soundPerturbation vA cA (t,x))
    (hRep : ∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a Rcorr x • ζ i t x)
    (hCorrection : ∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ freq^(-(N:ℝ)+Dq))
    (hPhysical : ∀ (t : Icc (0:ℝ) T) x, cNew (t,x) = (u t x).fst+1 ∧ vNew (t,x) = (u t x).snd)
    (ψ : SpaceTime → ℝ) (B Hψ : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (hHψ : ∀ j, 0 ≤ Hψ j) :
    let I := Icc (0:ℝ) S
    let J := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let j (t : I) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    let V (w : SpaceTime) := ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • (P.mean i w+P.oscillation i (w,freq*φ w))
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let Dφ := 1+‖toCov‖*B 0
    EqOn (fun w => (vA w,cA w)) (fun w => old w+V w) J →
    EqOn (fun w => (vOld w,cOld w)) old (I ×ˢ (univ : Set Space)) →
    (∀ t : I, amp (j t) = α) →
    ContDiffOn ℝ ∞ φ J → ContDiffOn ℝ ∞ normal J → ContDiffOn ℝ ∞ ψ J →
    (∀ (t : Icc (0:ℝ) T) x, HasFDerivAt (fun y => φ (t,y)) (toCov (normal (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ J z (1,0)) ψ J →
    ProfileTotalJetBound T normal 2 0 P.A P.r B → ProfileTotalJetBound T ψ 2 0 P.A P.r Hψ →
    Dφ ≤ Real.exp Ucost →
    let F := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))
    let M := (2:ℝ)^(q+1)*(2:ℝ)^q
    let W := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    let shift := (q:ℝ)+(q.factorial:ℝ)^2+(q:ℝ)^16
    let κ := F+6+(2:ℝ)^15+shift*(21+(2:ℝ)^15)+(N:ℝ)+M*(2:ℝ)^q
    let histCost := κ*Ucost
    histCost ≤ Lhist*Ξ → Real.log α+((q:ℝ)+2)*Real.log freq ≤ -(Lhist*Ξ) →
    histCost ≤ (1/4:ℝ)*Real.log freq → M*W/angularFourierFactor ≤ freq →
    ∃ (Bₕ : List Space → Trace S (HilbertSpatialL2 ℝ)) (Vₕ : List Space → Trace S (HilbertSpatialL2 Space)),
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Bₕ l t)) ∧
      (∀ n t, HasSpatialWeakDerivativesTo n (fun l => Vₕ l t)) ∧
      (∀ t, (Bₕ [] t : Space → ℝ) =ᵐ[volume] fun x => cNew (t,x)-cOld (t,x)) ∧
      (∀ t, (Vₕ [] t : Space → Space) =ᵐ[volume] fun x => vNew (t,x)-vOld (t,x)) ∧
      ∀ m ≤ q, ‖spatialSobolevTraceSize Bₕ m‖+‖spatialSobolevTraceSize Vₕ m‖ ≤ freq⁻¹ := by
  intro I J j V toCov Dφ hApprox hPrev hAmp hφ hNormal hψ hφgrad hφtime hNormalJet hψJet hDcost
    F M W shift κ histCost hHistCost hAlpha hCostFreq hFourier
  have hDφ : 0 ≤ Dφ := add_nonneg zero_le_one (mul_nonneg (norm_nonneg toCov) (hB 0))
  have hcut : Dq+4 ≤ (N:ℝ) := by linarith only [hOrder,Nat.cast_nonneg (α := ℝ) q]
  have hPhaseWords :=
    (closedPacketPhaseGraph_words_of_closed_phase hT P.exponent_nonneg P.radius_one_le
      φ ψ normal B Hψ hB hHψ hφ hNormal hψ hφgrad hφtime hNormalJet hψJet).1
  have hPhase (t : I) : ContDiff ℝ ∞ (fun x => φ (t,x)) :=
    hφ.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨(j t).property,mem_univ x⟩)
  obtain ⟨Bₕ,Vₕ,hBₕ,hVₕ,hBRep,hVRep,hSize⟩ :=
    P.exists_exactHistory_of_commonCost_and_frequency (G := P.r) (D := Dφ) hUcost hUgrad hCommon
      hCommon.2.1 hDcost hS hST hSOld ha ha' hR (zero_le_one.trans P.radius_one_le)
      hDφ hf hα q hcut PcA PvA PcOld PvOld u (ζ 0) (U 0) (hU 0)
      hApprox hPrev hAmp hPhase (fun t => hPhaseWords (j t)) hDifference (hRep 0) hHistCost hAlpha hCostFreq
      (hCorrection 0) hFourier
  refine ⟨Bₕ,Vₕ,hBₕ,hVₕ,?_,?_,hSize⟩
  · intro t
    filter_upwards [hBRep t] with x hx
    change (Bₕ [] t : Space → ℝ) x = (u (j t) x).fst-(cOld (t,x)-1) at hx
    have h := (hPhysical (j t) x).1
    change cNew (t,x) = (u (j t) x).fst+1 at h
    rw [hx,h]
    ring
  · intro t
    filter_upwards [hVRep t] with x hx
    change (Vₕ [] t : Space → Space) x = (u (j t) x).snd-vOld (t,x) at hx
    have h := (hPhysical (j t) x).2
    change vNew (t,x) = (u (j t) x).snd at h
    exact hx.trans (by rw [h])

end ChaplyginBlowup.Acoustic
