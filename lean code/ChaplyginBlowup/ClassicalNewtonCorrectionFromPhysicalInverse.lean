import ChaplyginBlowup.ClassicalSoundCorrectionFromInverseOutput
import ChaplyginBlowup.ClosedBackgroundPhysicalTimeWords

/-! Recover the classical linear correction from the physical weak
inverse, using the same closed background and the original forcing. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13000000 in
theorem exists_classicalSoundCorrection_of_physicalInverse
    {T a R : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hR : 0 < R)
    (c c' f : SpaceTime → ℝ) (v F : SpaceTime → Space) (W : SlabEnergy T)
    (hExt : EqOn c' c (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {d D V K : ℝ} (hd : 0 < d)
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ D ∧ ‖v (t,x)‖ ≤ V)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ K)
    (hf : Continuous f) (hF : Continuous F)
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd))
    (U S S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t))
    (hS₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t))
    (hSt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w))
      (S₁ w t) (Icc 0 T) t)
    (hInit : acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0) :
    let χ := conjugatingWeight a R
    let P (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • F z)
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ t : Icc (0:ℝ) T, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) →
    ∃ (w : SpaceTime → Space) (s : SpaceTime → ℝ),
      ContDiff ℝ 2 w ∧ ContDiff ℝ 2 s ∧
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => w (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => s (t,x))) ∧
      (∀ t : Icc (0:ℝ) T, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        χ x • energyPairMap (s (t,x),w (t,x))) ∧
      (∀ (t : Icc (0:ℝ) T) x, soundLinearization v c w s (t,x) = (F (t,x),f (t,x))) ∧
      ∀ x, s (0,x) = 0 := by
  intro χ P hUExt hSRep hS₀
  have hUniv : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ univ := subset_univ _
  have hcData := Pc.physical_coefficients isOpen_univ hc.contDiffOn hUniv
  have hvData := Pv.physical_coefficients isOpen_univ hv.contDiffOn hUniv
  have hcDiff (t : Icc (0:ℝ) T) (x : Space) : DifferentiableAt ℝ c (t,x) :=
    hc.differentiable (by norm_num) _
  have hvDiff (t : Icc (0:ℝ) T) (x : Space) : DifferentiableAt ℝ v (t,x) :=
    hv.differentiable (by norm_num) _
  have hUOrig : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd) := by
    filter_upwards [hUExt,ae_timeInterior T] with t ht hIn
    filter_upwards [ht] with x hx
    rw [hExt (show (t,x) ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space) from ⟨Ioo_subset_Icc_self hIn,mem_univ x⟩)] at hx
    exact hx
  have hCont : Continuous P :=
    energyPairMap.continuous.comp
      ((((conjugatingWeight_contDiff a R).continuous.comp continuous_snd).mul hf).prodMk
        (((conjugatingWeight_contDiff a R).continuous.comp continuous_snd).smul hF))
  have hcHi (z : SpaceTime) (hz : z ∈ slabInterior T) : ‖c z‖ ≤ D := by
    rw [Real.norm_eq_abs,abs_of_pos (hd.trans_le (hRange z.1 hz.1 z.2).1)]
    exact (hRange z.1 hz.1 z.2).2.1
  obtain ⟨w,s,hw,hs,hSpatial,hRead,hSolve,hStart⟩ :=
    exists_classicalSoundCorrection_of_weightedInverseOutput_on_slab hT ha hR c f v F W
      hc.continuous.measurable hv.continuous.measurable hd
      (fun z hz => (hRange z.1 hz.1 z.2).1) hcHi (fun z hz => (hRange z.1 hz.1 z.2).2.2)
      hJac hc.contDiffOn hv.contDiffOn hPair U S S₁ hU hS hS₁ hSt
      (fun t x => directional (1,0) c (t,x)) (fun t x => directional (1,0) v (t,x))
      hcData.2.1 hvData.2.1 hcData.2.2.2.2.1 hvData.2.2.2.2.1 hcDiff hvDiff
      hcData.1 hvData.1 hcData.2.2.2.1 hvData.2.2.2.1
      (Pc.hasDerivWithinAt_physical_word hcDiff hcData.1)
      (Pv.hasDerivWithinAt_physical_word hvDiff hvData.1)
      hCont.aestronglyMeasurable hUOrig hSRep
      (fun _ => hCont.comp (continuous_const.prodMk continuous_id)) hS₀
  exact ⟨w,s,hw,hs,hSpatial,hRead,hSolve,hStart hInit⟩

set_option maxHeartbeats 13000000 in
theorem exists_classicalNewtonCorrection_of_physicalInverse
    {T a R : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hR : 0 < R)
    (c c' f : SpaceTime → ℝ) (v F : SpaceTime → Space) (W : SlabEnergy T)
    (hExt : EqOn c' c (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {d D V K : ℝ} (hd : 0 < d)
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ D ∧ ‖v (t,x)‖ ≤ V)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ K)
    (hSource : ∀ (t : Icc (0:ℝ) T) x, (F (t,x),f (t,x)) = -soundResidual v c (t,x))
    (hf : Continuous f) (hF : Continuous F)
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd))
    (U S S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t))
    (hS₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t))
    (hSt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w))
      (S₁ w t) (Icc 0 T) t)
    (hInit : acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0) :
    let χ := conjugatingWeight a R
    let P (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • F z)
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ t : Icc (0:ℝ) T, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) →
    ∃ (w : SpaceTime → Space) (s : SpaceTime → ℝ),
      ContDiff ℝ 2 w ∧ ContDiff ℝ 2 s ∧
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => w (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => s (t,x))) ∧
      (∀ t : Icc (0:ℝ) T, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        χ x • energyPairMap (s (t,x),w (t,x))) ∧
      (∀ (t : Icc (0:ℝ) T) x, soundLinearization v c w s (t,x) = -soundResidual v c (t,x)) ∧
      ∀ x, s (0,x) = 0 := by
  intro χ P hUExt hSRep hS₀
  obtain ⟨w,s,hw,hs,hSpatial,hRead,hSolve,hStart⟩ := exists_classicalSoundCorrection_of_physicalInverse
    hT ha hR c c' f v F W hExt hc hv Pc Pv hd hRange hJac hf hF hPair U S S₁
    hU hS hS₁ hSt hInit hUExt hSRep hS₀
  exact ⟨w,s,hw,hs,hSpatial,hRead,fun t x => (hSolve t x).trans (hSource t x),hStart⟩

end ChaplyginBlowup.Acoustic
