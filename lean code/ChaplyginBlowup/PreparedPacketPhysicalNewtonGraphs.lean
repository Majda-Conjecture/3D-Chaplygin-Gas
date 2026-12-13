import ChaplyginBlowup.PreparedPacketGraphsFromCompletedPrefix
import ChaplyginBlowup.PreparedPacketClosedMeasuredGraph
import ChaplyginBlowup.PreparedPacketNormalizedPhysicalTraces
import ChaplyginBlowup.PreparedPacketNewtonSourceReadout

/-! Construct the physical Newton inputs of one completed finite prefix.
The state, source, physical representatives and closed paths all refer to
that same finite phase graph and the same correction radius. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray DerivativeWeight Sobolev TimeSobolev Newton

/-- The fixed physical-embedding constant, chosen before all packet data. -/
def preparedPacketClosedGraphDerivativeConstant : ℝ :=
  exists_preparedPacket_measuredClosedGraph.choose

theorem preparedPacketClosedGraphDerivativeConstant_pos :
    0 < preparedPacketClosedGraphDerivativeConstant :=
  exists_preparedPacket_measuredClosedGraph.choose_spec.1

/-- The physical derivative cap has a fixed exponential budget once the
graph norm is at most the frequency. No finite-prefix cost enters this exponent. -/
theorem preparedPacket_closedGraphDerivativeCap_le_exp
    {freq G size : ℝ} (hf : 1 ≤ freq) (hG : 1 ≤ G) (hLog : Real.log freq ≤ G)
    (hSize : size ≤ freq) :
    max 1 (preparedPacketClosedGraphDerivativeConstant*(freq^6*size)) ≤
      Real.exp ((7+Real.log (max 1 preparedPacketClosedGraphDerivativeConstant))*G) := by
  let C := preparedPacketClosedGraphDerivativeConstant
  let D := max 1 C
  have hp := zero_lt_one.trans_le hf
  have hC : 0 ≤ C := preparedPacketClosedGraphDerivativeConstant_pos.le
  have hD : 1 ≤ D := le_max_left _ _
  have hLogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hJet : C*(freq^6*size) ≤ D*freq^7 := calc
    _ ≤ C*(freq^6*freq) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hSize (pow_nonneg hp.le 6)) hC
    _ = C*freq^7 := congrArg (C*·) (pow_succ freq 6).symm
    _ ≤ D*freq^7 := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hp.le 7)
  have hExp : D*freq^7 ≤ Real.exp ((7+Real.log D)*G) := calc
    _ = Real.exp (Real.log D+7*Real.log freq) := by
      rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le hD),
        show 7*Real.log freq = ((7:ℕ):ℝ)*Real.log freq from rfl,
        Real.exp_nat_mul,Real.exp_log hp]
    _ ≤ _ := Real.exp_le_exp.mpr
      ((add_le_add (le_mul_of_one_le_right hLogD hG)
        (mul_le_mul_of_nonneg_left hLog (by norm_num))).trans_eq (by ring))
  exact max_le (Real.one_le_exp (mul_nonneg (add_nonneg (by norm_num) hLogD)
    (zero_le_one.trans hG))) (hJet.trans hExp)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
theorem ClosedSoundProfilePrefix.exists_physicalNewtonGraphs_of_completedPrefix
    {T a R Rcorr Peak freq G : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hN : 2 ≤ N) (hf : 1 ≤ freq) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 0 < R) (hRcorr : 1 ≤ Rcorr) (hRRcorr : R ≤ Rcorr)
    (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (b : ℕ) (hb : 6 ≤ b) (ψ : SpaceTime → ℝ) (C B Hparent Hψ : ℕ → ℝ) :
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
    1 ≤ G → Real.log freq ≤ G → L ≤ freq → Ader ≤ G →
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
  intro I S Si d V Q Z J A₀ Ader toCov D Ctime wt Sc Rc HC L p hG hLog hGate hAd
    hOld hφ hNormal hψ hGrad hCov hTime hExact hB hHψ hC hHr hOldJet hnWord hnJet htJet hPar
  have constructed := P.exists_scaledGraphs_of_completedPrefix
    hT hN hf ha ha' hR hRcorr hRRcorr hPeak hAmp b ψ C B Hparent Hψ
    hOld hφ hNormal hψ hGrad hCov hTime hExact hB hHψ hC hHr hOldJet hnWord hnJet htJet hPar
  have hL : 1 ≤ L := constructed.1
  let states := constructed.2.choose
  let sources := constructed.2.choose_spec.choose
  have hState := constructed.2.choose_spec.choose_spec.1
  have hSource := constructed.2.choose_spec.choose_spec.2.1
  have hSize := constructed.2.choose_spec.choose_spec.2.2
  let base := states 0
  let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
  let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
  let raw := (freq⁻¹)^N • readout 0 (sources 0)
  have orders := preparedPacket_normalized_graphOrders_of_physical_traces
    hT hf hG hLog hL hGate hAd b N
    (fun t x => soundFibreEquiv (Z (t,x))-soundRest)
    (fun t x => soundFibreEquiv (Q (phaseGraph freq φ (t,x))))
    states sources hState hSource hSize
  have hLower (n : ℕ) : lower n (states n) = base := (orders.1 n).1
  have hNorm : ‖base‖ ≤ L := orders.2.1
  have hCoupled : carlemanOrderNorm G freq lower base+
      ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq readout raw ≤
        ENNReal.ofReal (Real.exp (2*G)) := orders.2.2
  have hFinite : carlemanOrderNorm G freq lower base ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hCoupled)
  have closed := P.stateAndResidualClosedWords hT hN hf hPeak hAmp C B Hparent
    hOld hφ hNormal hGrad hExact (fun j hj => ⟨hC j hj,hB j⟩) hHr hOldJet hnWord hPar
  have hZsmooth : ContDiffOn ℝ ∞ Z S := closed.2.1
  have hQsmooth : ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) := closed.2.2.1
  have hJetResidual : EqOn (fun z => freq^N • soundJetResidual (Z z) (fderivWithin ℝ Z S z))
      (Q ∘ phaseGraph freq φ) S := closed.2.2.2.2.1
  have measured := exists_preparedPacket_measuredClosedGraph.choose_spec.2
    hT hf ha ha' hRcorr hb base N Z φ Q hFinite hZsmooth
    (fun n => ⟨states n,hLower n⟩) (hState 0) hJetResidual
  let v := measured.choose
  let c := measured.choose_spec.choose
  have representative := measured.choose_spec.choose_spec
  have hv : ContDiff ℝ 2 v := representative.1
  have hc : ContDiff ℝ 2 c := representative.2.1
  have hAgree : EqOn (fun z => (v z,c z)) Z S := representative.2.2.1
  have hPc := representative.2.2.2.1
  have hPv := representative.2.2.2.2.1
  have hRep := representative.2.2.2.2.2.1
  have hResidual := representative.2.2.2.2.2.2.1
  have hDer := representative.2.2.2.2.2.2.2.1
  have hLip := representative.2.2.2.2.2.2.2.2
  have hSlice (t : I) : ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => c (t,x)) := by
    have hz : ContDiff ℝ ∞ (fun x : Space => Z (t,x)) :=
      hZsmooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun x => ⟨t.property,mem_univ x⟩)
    have hvEq : (fun x => v (t,x)) = fun x => (Z (t,x)).fst :=
      funext fun x => congrArg Prod.fst (hAgree ⟨t.property,mem_univ x⟩)
    have hcEq : (fun x => c (t,x)) = fun x => (Z (t,x)).snd :=
      funext fun x => congrArg Prod.snd (hAgree ⟨t.property,mem_univ x⟩)
    rw [hvEq,hcEq]
    exact ⟨hz.fst,hz.snd⟩
  let Aop := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hRcorr)
  let Bop := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hRcorr) b (by omega)
  let source := angularFourierFactor • (Aop base+Bop base base)
  have hSourceEq (n : ℕ) : (freq⁻¹)^N • readout n (sources n) = source :=
    preparedPacket_newtonSourceReadout_eq_of_closed_residual hT p ha
      (zero_lt_one.trans_le hRcorr) b (by omega) N n base (sources n) v c
      (fun z => Q (phaseGraph freq φ z)) hv hc hSlice hRep hResidual (hSource n)
  have hActual : raw = source := hSourceEq 0
  rw [hActual] at hCoupled
  exact ⟨hL,states,sources,v,c,hState,hSource,hSize,fun n => ⟨hLower n,hSourceEq n⟩,
    hNorm,hFinite,hCoupled,hv,hc,hAgree,hSlice,hPc,hPv,hRep,hQsmooth,hResidual,hDer,hLip⟩

end ChaplyginBlowup.Acoustic
