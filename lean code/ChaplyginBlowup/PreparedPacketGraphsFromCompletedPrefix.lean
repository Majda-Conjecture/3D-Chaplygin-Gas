import ChaplyginBlowup.PreparedPacketActualPhaseGraphs
import ChaplyginBlowup.SoundProfileTerminalStateResidual
import ChaplyginBlowup.ExactPacketPhaseGraphTimeWords
import ChaplyginBlowup.PhysicalProfileCylinderWeightRadius

/-! Construct the two Newton graphs directly from the same completed
finite prefix and transport phase, using the original residual grade. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight
open Sobolev (angularFourierFactor)

/-- The graph radius at the retained order. The coefficient bounds and
phase geometry determine it before the frequency is chosen. -/
def preparedPacketPhaseGraphOrderCap (A r C H G D : ℝ) (b : ℕ) : ℝ :=
  let A₀ := max A 33
  let r₀ := 6*r
  let A₂ := (2:ℝ)^15*(A₀+(1+A₀))
  let p : ℝ := 2*Real.pi
  let R₁ := 4*r₀
  let L := max 1 (G*(D*(4*R₁)+2)*Real.exp A₂)
  let H₁ (q o : ℕ) := (1+3*((q:ℝ)+1)*‖(lsmul ℝ ℝ : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)‖*C)^q*
    (3*H)*r₀^(q+o)*Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+((q+o:ℕ):ℝ))^16)
  let C₂ (q o : ℕ) := angularFourierFactor*(Real.sqrt (2/p+2*p)*(H₁ q o*R₁*Real.exp A₂))
  let Ader := (2:ℝ)^15*A₂
  max (8*L) ((C₂ 2 0+C₂ 1 1)*(8*L)^b*(b.factorial:ℝ)^2*Real.exp (Ader*(b:ℝ)^16))

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 28000000 in
theorem ClosedSoundProfilePrefix.exists_scaledGraphs_of_completedPrefix
    {T a R Rcorr Peak freq : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 0 < R) (hRcorr : 1 ≤ Rcorr) (hRRcorr : R ≤ Rcorr)
    (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (b : ℕ) (ψ : SpaceTime → ℝ) (C B Hparent Hψ : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let d := transverseLabelAngleAxis
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
    let Z (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    let J (W : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre W) j t m
    let A₀ := max P.A 33
    let Ader := (2:ℝ)^15*((2:ℝ)^15*(A₀+(1+A₀)))
    let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
    let D := 1+‖toCov‖*B 0
    let Ctime := ∑ j ∈ Finset.range 3, Hψ j
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ Finset.Icc 1 N, wt i j
    let Rc (j : ℕ) := ∑ k ∈ Finset.Icc N (2*N), closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ Finset.range 4, Sc j)+(∑ j ∈ Finset.range 3, |Rc j|)
    let L := preparedPacketPhaseGraphOrderCap P.A (2*P.r) Ctime HC P.r D b
    let p := zero_lt_one.trans_le hf
    ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ψ S →
    EqOn normal (spatialGradient φ) Si →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ S z (1,0)) ψ S →
    EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
    (∀ j, 0 ≤ B j) → (∀ j, 0 ≤ Hψ j) → (∀ j ≤ 2, 0 ≤ C j) → (∀ j ≤ 3, 0 ≤ Hparent j) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ B j*weight (m+j) P.A P.r) →
    ProfileTotalJetBound T normal 2 0 P.A P.r B → ProfileTotalJetBound T ψ 2 0 P.A P.r Hψ →
    ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
    1 ≤ L ∧ ∃ (states : ∀ n, ScaledSoundCorrectionSpace hT.le p (b+n))
      (sources : ∀ n, ScaledSoundSourceSpace hT.le p (b+n)),
      (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+n) (states n) t :
        Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • (soundFibreEquiv (Z (t,x))-soundRest)) ∧
      (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 1 (b+n) (sources n) t :
        Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • soundFibreEquiv (Q (phaseGraph freq φ (t,x)))) ∧
      ∀ n, ‖states n‖+‖sources n‖ ≤ L^(n+1)*(n.factorial:ℝ)^2*Real.exp (Ader*(n:ℝ)^16) := by
  intro I S Si d V Q Z J A₀ Ader toCov D Ctime wt Sc Rc HC L p
    hOld hφ hNormal hψ hGrad hCov hTime hExact hB hHψ hC hHr hOldJet hnWord hnJet htJet hPar
  let F (z : SpaceTime × ℝ) := (old z.1-((0,1):SoundState))+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i z
  have hr := P.radius_one_le
  have hA := P.exponent_nonneg
  have hr₂ : 1 ≤ 2*P.r := by linarith only [hr]
  obtain ⟨hSpace,_,hTimeWords⟩ := closedPacketPhaseGraph_words_of_closed_phase hT hA hr φ ψ normal B Hψ hB hHψ
    hφ hNormal hψ hCov hTime hnJet htJet
  obtain ⟨hHC,_,_,_,_,hF,hQ⟩ := P.stateAndResidualClosedWords hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hExact (fun j hj => ⟨hC j hj,hB j⟩) hHr hOldJet hnWord hPar
  have hD : 0 ≤ D := by dsimp only [D]; positivity [hB 0]
  have hCtime : 0 ≤ Ctime := Finset.sum_nonneg fun j _ => hHψ j
  have ht (t : I) (j : ℕ) (hj : j ≤ 2) (m : ℕ) (x : Space × ℝ) :=
    (hTimeWords t j hj m x).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := Hψ) (fun j _ => hHψ j) (show j ∈ Finset.range 3 from Finset.mem_range.mpr (by omega)))
      (by unfold weight; positivity : 0 ≤ weight (m+j) P.A (2*P.r)))
  have hWeight (m : ℕ) : weight m P.A P.r ≤ weight m P.A (2*P.r) := by
    unfold weight
    have hr₀ := zero_le_one.trans hr
    have hLarge : P.r ≤ 2*P.r := by linarith only [hr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hLarge m) (sq_nonneg _))
      (Real.exp_nonneg _)
  have lift {E : Type} [NormedAddCommGroup E] {W : Space × ℝ → E} {H : ℝ} (hH : 0 ≤ H) (m : ℕ)
      (hw : MemLp W 2 (profileCylinderMeasure a R)) (hsize : lpNorm W 2 (profileCylinderMeasure a R) ≤ H*weight m P.A P.r) :
      MemLp W 2 (profileCylinderMeasure a Rcorr) ∧ lpNorm W 2 (profileCylinderMeasure a Rcorr) ≤ H*weight m P.A (2*P.r) := by
    obtain ⟨hm,hs⟩ := profileCylinder_memLp_and_norm_of_larger_radius ha hR hRRcorr hw
    exact ⟨hm,hs.trans (hsize.trans (mul_le_mul_of_nonneg_left (hWeight m) hH))⟩
  have hState (t : I) (j : ℕ) (hj : j ≤ 3) (m : ℕ) := by
    obtain ⟨hmem,hsize,_,_⟩ := hF t j hj m
    exact lift (W := J F t j m) hHC (m+j) (by simpa only [inv_one] using hmem) (by simpa only [inv_one] using hsize)
  have hResid (t : I) (j : ℕ) (hj : j ≤ 2) (m : ℕ) := by
    obtain ⟨hmem,hsize,_,_⟩ := hQ t j hj m
    exact lift (W := J Q t j m) hHC (m+j+1) hmem hsize
  have hp := P.completedStateWords hT hAmp
  have hV i (hi : i ∈ Finset.Icc 1 N) : ContDiffOn ℝ ∞ (V i) (S ×ˢ (univ : Set ℝ)) ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V i (z,θ)) (2*Real.pi) := ⟨(hp i hi).1,(hp i hi).2.1⟩
  obtain ⟨hL,st,src,hst,hsrc,hsize⟩ := exists_preparedPacket_scaledGraphs_of_completedProfileWords
    (r := 2*P.r) (G := P.r) hT hf (by rwa [abs_of_nonneg ha]) hRcorr hA hr₂
      hCtime hHC hHC (zero_le_one.trans hr) hD old φ V N b hOld hφ hV P.coefficients_zero hSpace ht
      (fun t j hj m => hState t j (hj.trans (by decide)) m) (fun t m => hState t 3 le_rfl m)
      (fun t j hj m => hResid t j (hj.trans (by decide)) m) (fun t m => hResid t 2 le_rfl m)
  exact ⟨hL,st,src,hst,hsrc,hsize⟩

end ChaplyginBlowup.Acoustic
