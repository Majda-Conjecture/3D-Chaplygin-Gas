import ChaplyginBlowup.PhysicalVelocityFromGraph
import ChaplyginBlowup.L2DensityEquivalence
import ChaplyginBlowup.SlabPointwiseAlgebra

/-! The real Hilbert equivalence relating Eulerian mass to Bochner labels. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 2400000 in
/-- Actual flow composition, square-root mass multiplication, and slicing
give a linear isometry with the prescribed physical representation. -/
theorem exists_normalisedSlabL2Equiv {T : ℝ} {X Y : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hY : Measurable Y)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) :
    ∃ L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2,
      ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        L f t a = pullNormalised X ρ f (t,a) := by
  let w := lagrangianMass X ρ
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let ν := μ.withDensity (ENNReal.ofReal ∘ w)
  have hm : AEMeasurable w μ := by
    change AEMeasurable w ((timeMeasure T).prod volume)
    rwa [← slabVolume_eq_prod]
  have hp : ∀ᵐ z ∂μ, 0 < w z := by
    change ∀ᵐ z ∂(timeMeasure T).prod volume, 0 < w z
    rwa [← slabVolume_eq_prod]
  have hPr : MeasurePreserving (flowLift X) ν (slabMassMeasure T ρ) := by
    change MeasurePreserving (flowLift X) (((timeMeasure T).prod volume).withDensity (ENNReal.ofReal ∘ w)) _
    rwa [← slabVolume_eq_prod]
  let R := Lp.compMeasurePreservingₗᵢ (E := Space) (p := 2) ℝ (flowLift X) hPr
  obtain ⟨S,hS⟩ := exists_sqrtDensityL2Equiv (E := Space) hm hp
  let A := slabL2Slices T
  let L := (A.toLinearIsometry.comp S.toLinearIsometry).comp R
  have hac : μ ≪ ν := withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp_aemeasurable hm) (hp.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  have hL (f : MassSlabL2 T ρ) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), L f t a = pullNormalised X ρ f (t,a) := by
    have hR := hac.ae_le (Lp.coeFn_compMeasurePreserving f hPr)
    have hRep : (S (R f) : SpaceTime → Space) =ᵐ[μ] pullNormalised X ρ f := by
      filter_upwards [hS (R f), hR] with z hz hq
      change R f z = f (flowLift X z) at hq
      exact hz.trans (congrArg (fun b : Space => Real.sqrt (w z) • b) hq)
    filter_upwards [slabL2Slices_ae (S (R f)), Measure.ae_ae_of_ae_prod hRep] with t ht hqt
    filter_upwards [ht,hqt] with a ha hqa
    exact ha.trans hqa
  have hSurj : Function.Surjective L := by
    intro g
    obtain ⟨r,hr,hrAE,_⟩ := exists_physical_of_bochnerLabel hpres hY hInv hwm hwp g
    let f := hr.toLp r
    have hraw : (fun z : SpaceTime => f (flowLift X z)) =ᵐ[μ] r ∘ flowLift X :=
      hac.ae_le (hPr.quasiMeasurePreserving.ae_eq_comp hr.coeFn_toLp)
    refine ⟨f,Lp.ext ?_⟩
    filter_upwards [hL f,hrAE,Measure.ae_ae_of_ae_prod hraw] with t ht hrt hq
    apply Lp.ext
    filter_upwards [ht,hrt,hq] with a ha hra hfa
    change f (flowLift X (t,a)) = r (flowLift X (t,a)) at hfa
    exact ha.trans ((congrArg (fun y : Space => Real.sqrt (w (t,a)) • y) hfa).trans hra.symm)
  exact ⟨LinearIsometryEquiv.ofSurjective L hSurj,hL⟩


set_option maxHeartbeats 1300000 in
/-- The mass class formed from a physical representative has the same
normalised pullback as that representative. -/
theorem normalisedSlab_rep_toLp {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2)
    (hL : ∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L f t a = pullNormalised X ρ f (t,a))
    {f : SpaceTime → Space} (hf : MemLp f 2 (slabMassMeasure T ρ)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      L (hf.toLp f) t a = pullNormalised X ρ f (t,a) := by
  have hAC : slabVolume T ≪ slabMassMeasure T (lagrangianMass X ρ) :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hwm)
      (hwp.mono fun _ h => (ENNReal.ofReal_pos.mpr h).ne')
  have h := hAC.ae_le (hpres.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  rw [slabVolume_eq_prod] at h
  filter_upwards [hL (hf.toLp f),Measure.ae_ae_of_ae_prod h] with t ht h'
  filter_upwards [ht,h'] with a ha hfa
  exact ha.trans (congrArg (fun w : Space => Real.sqrt (lagrangianMass X ρ (t,a)) • w) hfa)

end ChaplyginBlowup.Acoustic
