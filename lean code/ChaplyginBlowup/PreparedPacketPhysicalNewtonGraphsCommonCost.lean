import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphs
import ChaplyginBlowup.SoundProfileCompletedGraphCommonCost

/-! One common completed-prefix cost supplies the graph and order-exponent
frequency gates before constructing the actual physical Newton inputs. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- The graph cost constant is fixed before the finite prefix. The actual
state, source and physical representative are constructed from that prefix. -/
theorem ClosedSoundProfilePrefix.exists_physicalNewtonGraphs_of_commonCost
    (b : ℕ) (hb : 6 ≤ b) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧
    ∀ {T a R Rcorr Peak freq G U UA : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 0 < R) (hRcorr : 1 ≤ Rcorr) (hRRcorr : R ≤ Rcorr)
    (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (ψ : SpaceTime → ℝ) (C B Hparent Hψ : ℕ → ℝ),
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
    1 ≤ G → Real.log freq ≤ G → 1 ≤ UA → UA ≤ U → Peak ≤ Real.exp U →
    P.CommonCostBound U UA →
    Cb*((1025+3*((N:ℝ)+1)+‖toCov‖)*U) ≤ Real.log freq → (2:ℝ)^30*67*UA ≤ G →
    ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ ψ S →
    EqOn normal (spatialGradient φ) Si →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ S z (1,0)) ψ S →
    EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
    (∀ j, 0 ≤ B j) → (∀ j, 0 ≤ Hψ j) →
    (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ B j ≤ Real.exp U) →
    (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
    (∀ j ≤ 2, Hψ j ≤ Real.exp U) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
    (∀ (t : I) j, j ≤ 2 → ∀ m x,
      ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ B j*weight (m+j) P.A P.r) →
    ProfileTotalJetBound T normal 2 0 P.A P.r B → ProfileTotalJetBound T ψ 2 0 P.A P.r Hψ →
    ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) ((fun z => old z-((0,1):SoundState)) ∘ Prod.fst) Hparent →
    L ≤ freq ∧ Ader ≤ G ∧ 1 ≤ L ∧ ∃ (states : ∀ n, ScaledSoundCorrectionSpace hT.le p (b+n))
      (sources : ∀ n, ScaledSoundSourceSpace hT.le p (b+n))
      (v : SpaceTime → Space) (c : SpaceTime → ℝ),
    let base := states 0
    let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
    let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
    let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    let Aop := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hRcorr)
    let Bop := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hRcorr) b (by omega)
    let source := angularFourierFactor • (Aop base+Bop base base)
    let Kphys := preparedPacketClosedGraphDerivativeConstant*(freq^6*‖base‖)
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+n) (states n) t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • (soundFibreEquiv (Z (t,x))-soundRest)) ∧
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 1 (b+n) (sources n) t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • soundFibreEquiv (Q (phaseGraph freq φ (t,x)))) ∧
    (∀ n, ‖states n‖+‖sources n‖ ≤ L^(n+1)*(n.factorial:ℝ)^2*Real.exp (Ader*(n:ℝ)^16)) ∧
    (∀ n, lower n (states n) = base ∧ (freq⁻¹)^N • readout n (sources n) = source) ∧
    ‖base‖ ≤ L ∧ carlemanOrderNorm G freq lower base ≠ ⊤ ∧
    carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq readout source ≤
      ENNReal.ofReal (Real.exp (2*G)) ∧
    ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) Z S ∧
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => c (t,x))) ∧
    Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
    (∀ t : I, (trace base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a Rcorr x • soundPerturbation v c (t,x)) ∧
    ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) ∧
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S ∧
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      ‖fderiv ℝ c z‖ ≤ Kphys ∧ ‖fderiv ℝ v z‖ ≤ Kphys ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ Kphys) ∧
    ∀ t ∈ I, LipschitzWith (Real.toNNReal Kphys) (fun x => velocityJacobian v (t,x)) := by
  let cost := ClosedSoundProfilePrefix.phaseGraphCost_le_of_commonCost b
  refine ⟨cost.choose,cost.choose_spec.1,?_⟩
  intro T a R Rcorr Peak freq G U UA N X normal K old φ amp leading P hT hN hf ha ha'
    hR hRcorr hRRcorr hPeak hAmp ψ C B Hparent Hψ I S Si d V Q Z J A₀ Ader toCov D Ctime wt Sc Rc HC L p
    hG hLog hUA hAU hPeakU hCost hGate hAdGate hOld hφ hNormal hψ hGrad hCov hTime hExact
    hB hHψ hCB hHr hHψcost hOldJet hnWord hnJet htJet hPar
  have costBound : L ≤ Real.exp (cost.choose*((1025+3*((N:ℝ)+1)+‖toCov‖)*U)) ∧
      Ader ≤ (2:ℝ)^30*67*UA :=
    cost.choose_spec.2 P hUA hAU hPeak hPeakU hCost C B Hparent Hψ
      (fun j hj => ⟨(hCB j hj).1,⟨hB j,(hCB j hj).2⟩⟩) hHr
      (fun j hj => ⟨hHψ j,hHψcost j hj⟩)
  have gates : L ≤ freq ∧ Ader ≤ G :=
    ⟨costBound.1.trans ((Real.exp_le_exp.mpr hGate).trans_eq (Real.exp_log (zero_lt_one.trans_le hf))),
      costBound.2.trans hAdGate⟩
  exact ⟨gates.1,gates.2,P.exists_physicalNewtonGraphs_of_completedPrefix
    hT hN hf ha ha' hR hRcorr hRRcorr hPeak hAmp b hb ψ C B Hparent Hψ
    hG hLog gates.1 gates.2 hOld hφ hNormal hψ hGrad hCov hTime hExact hB hHψ
    (fun j hj => (hCB j hj).1.1) (fun j hj => (hHr j hj).1) hOldJet hnWord hnJet htJet hPar⟩

end ChaplyginBlowup.Acoustic
