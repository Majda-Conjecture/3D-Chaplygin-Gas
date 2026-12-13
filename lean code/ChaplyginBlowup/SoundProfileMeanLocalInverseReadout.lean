import ChaplyginBlowup.SoundProfileClosedMeanSolve
import ChaplyginBlowup.ClassicalSoundCorrectionFromInverseOutput
import ChaplyginBlowup.ClosedBackgroundPhysicalTimeWords
import ChaplyginBlowup.WeightedInverseSourceClosedTrace

/-! Read the mean on the original closed slab when the background is
extended with two joint derivatives only on a neighborhood of the slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev

set_option maxHeartbeats 25500000 in
theorem exists_closedProfileMean_of_localInverseOutput
    {T a R : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hR : 0 < R)
    {O : Set SpaceTime} (hO : IsOpen O)
    (hSO : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (G : SpaceTime → SoundState) (W : SlabEnergy T)
    (hc₂ : ContDiffOn ℝ 2 c O) (hv₂ : ContDiffOn ℝ 2 v O) (hcm : Measurable c) (hvm : Measurable v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {d D V K : ℝ} (hd : 0 < d)
    (hRange : ∀ z ∈ slabInterior T, d ≤ c z ∧ c z ≤ D ∧ ‖v z‖ ≤ V)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ K)
    (U F F₁ : List Space → Trace T EnergySpace) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let g (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
    let Gcl (z : SpaceTime) := G (projIcc 0 T hT.le z.1,z.2)
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ G S →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F₁ w t)) →
    (∀ w (t : I), HasDerivWithinAt (traceExtension hT.le (F w)) (F₁ w t) I t) →
    (∀ t : I, (F [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
    IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*(Gcl z).snd) (fun z => (Gcl z).fst)
      (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0 →
    ∃ M : SpaceTime → SoundState, ContDiffOn ℝ ∞ M S ∧ (∀ x, (M (0,x)).snd = 0) ∧
      (∀ (t : I) x, soundJetResidual (v (t,x),c (t,x)) (fderiv ℝ M (t,x))+
        soundSpaceOperator (M (t,x)) (fderiv ℝ (fun z => (v z,c z)) (t,x)) = G (t,x)) ∧
      let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
      let A := weightedProfileMeanCoefficient a R (fun z => energyPairMap (c z,v z))
      (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => u (t,x)) ∧
      ∀ j (t : I) x, profileSlabTimeSlice T u (j+1) t x = profileSlabTimeSlice T g j t x+
        ∑ k ∈ Finset.range (j+1), j.choose k • (profileSlabTimeSlice T (closedSoundSpatialOperator A) k t x)
          (profileSlabTimeSlice T u (j-k) t x,fderiv ℝ (profileSlabTimeSlice T u (j-k) t) x) := by
  intro I S χ g Gcl hc hv hG hU hF hF₁ hFT hFRep hWeak hURep hInit
  have hSub : (slabInterior T : Set SpaceTime) ⊆ O := fun _ hz => hSO ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hCD (t : I) (x : Space) : DifferentiableAt ℝ c (t,x) :=
    (hc₂.contDiffAt (hO.mem_nhds (hSO ⟨t.property,mem_univ x⟩))).differentiableAt (by norm_num)
  have hVD (t : I) (x : Space) : DifferentiableAt ℝ v (t,x) :=
    (hv₂.contDiffAt (hO.mem_nhds (hSO ⟨t.property,mem_univ x⟩))).differentiableAt (by norm_num)
  have hcData := Pc.physical_coefficients hO hc₂ hSO
  have hvData := Pv.physical_coefficients hO hv₂ hSO
  have hClamp : Continuous Gcl := hG.continuousOn.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
    (fun z => ⟨(projIcc 0 T hT.le z.1).property,mem_univ _⟩)
  let f (z : SpaceTime) := (Gcl z).snd
  let Q (z : SpaceTime) := (Gcl z).fst
  let H (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • Q z)
  have hH : Continuous H := energyPairMap.continuous.comp
    ((((conjugatingWeight_contDiff a R).continuous.comp continuous_snd).mul hClamp.snd).prodMk
      (((conjugatingWeight_contDiff a R).continuous.comp continuous_snd).smul hClamp.fst))
  have hGclAt (t : I) (x : Space) : Gcl (t,x) = G (t,x) := by
    simp only [Gcl,projIcc_of_mem hT.le t.property]
  have hHAt (t : I) (x : Space) : H (t,x) = g (t,x) := by
    change energyPairMap (χ x • ((Gcl (t,x)).snd,(Gcl (t,x)).fst)) = _
    rw [hGclAt t, map_smul]
  have hHRep (t : I) : (F [] t : Space → AcousticFibre) =ᵐ[volume] fun x => H (t,x) :=
    (hFRep t).mono fun x hx => hx.trans (hHAt t x).symm
  have hHAe : ∀ᵐ t ∂timeMeasure T, (fun x => H (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (F []) t : Space → AcousticFibre) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have h := Ioc_subset_Icc_self ht
    simp only [traceExtension,projIcc_of_mem hT.le h]
    exact (hHRep ⟨t,h⟩).symm
  have hcHi (z : SpaceTime) (hz : z ∈ slabInterior T) : ‖c z‖ ≤ D := by
    rw [Real.norm_eq_abs,abs_of_pos (hd.trans_le (hRange z hz).1)]
    exact (hRange z hz).2.1
  obtain ⟨w,s,hw,hs,hSlices,hRead,hSolve,hInitRead⟩ := exists_classicalSoundCorrection_of_weightedInverseOutput_on_slab
    hT ha hR c f v Q W hcm hvm hd (fun z hz => (hRange z hz).1) hcHi (fun z hz => (hRange z hz).2.2)
    hJac (hc₂.mono hSub) (hv₂.mono hSub) hWeak U F F₁ hU hF hF₁ hFT
    (fun t x => directional (1,0) c (t,x)) (fun t x => directional (1,0) v (t,x))
    hcData.2.1 hvData.2.1 hcData.2.2.2.2.1 hvData.2.2.2.2.1 hCD hVD hcData.1 hvData.1
    hcData.2.2.2.1 hvData.2.2.2.1 (Pc.hasDerivWithinAt_physical_word hCD hcData.1)
    (Pv.hasDerivWithinAt_physical_word hVD hvData.1) hH.aestronglyMeasurable hURep hHAe
    (fun _ => hH.comp (continuous_const.prodMk continuous_id)) hHRep
  let M (z : SpaceTime) : SoundState := (w z,s z)
  have hM₂ : ContDiff ℝ 2 M := hw.prodMk hs
  have hRows (t : I) (x : Space) : soundJetResidual (v (t,x),c (t,x)) (fderiv ℝ M (t,x))+
      soundSpaceOperator (M (t,x)) (fderiv ℝ (fun z => (v z,c z)) (t,x)) = G (t,x) := by
    rw [← soundLinearization_eq_firstJets (Z := fun z => (v z,c z)) ((hVD t x).prodMk (hCD t x))
      (hM₂.differentiable (by norm_num) (t,x))]
    exact (hSolve t x).trans (by simp only [f,Q,hGclAt t])
  obtain ⟨hM,hSpatial,hRate⟩ := profileMean_closedRegularity_of_physicalTrace hT hR v c M G U hU hM₂
    hv hc hG (fun t x => ⟨hVD t x,hCD t x⟩) (fun t => (hSlices t).1.prodMk (hSlices t).2) hRows hRead
  have hg : ContDiffOn ℝ ∞ g S := ((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  have hZ : ContDiffOn ℝ ∞ (fun z => energyPairMap (c z,v z)) S := energyPairMap.contDiff.comp_contDiffOn (hc.prodMk hv)
  refine ⟨M,hM,hInitRead hInit,hRows,hRead,?_⟩
  exact closedLinearSound_timeRecurrence hT _ g _ (weightedProfileMeanCoefficient_contDiffOn hT a hR hZ) hg
    (hSpatial []) (hRate [])

end ChaplyginBlowup.Acoustic
