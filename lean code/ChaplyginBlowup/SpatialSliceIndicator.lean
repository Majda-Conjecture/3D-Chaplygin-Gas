import ChaplyginBlowup.ProductL2Swap
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The two exact L² slice orders on finite-measure spatial indicators. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

def indicatorSpatialL2 {s : Set Space} (hs : MeasurableSet s)
    (hm : (volume : Measure Space) s ≠ ∞) : Space →L[ℝ] SpatialL2 := by
  let L : Space →ₗ[ℝ] SpatialL2 :=
    { toFun := indicatorConstLp 2 hs hm
      map_add' := by intro a b; rw [indicatorConstLp_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := c • v),
          indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := v),
          Lp.coeFn_smul c (indicatorConstLp 2 hs hm v)] with x hx hv hcx
        change indicatorConstLp 2 hs hm (c • v) x = (c • indicatorConstLp 2 hs hm v) x
        change (c • indicatorConstLp 2 hs hm v) x = c • indicatorConstLp 2 hs hm v x at hcx
        rw [hx,hcx,hv]
        by_cases h : x ∈ s
        · simp only [indicator_of_mem h]
        · simp only [indicator_of_notMem h,smul_zero] }
  refine L.mkContinuous ((volume : Measure Space).real s ^ (1 / (2 : ℝ))) ?_
  intro v
  change ‖indicatorConstLp 2 hs hm v‖ ≤ _
  rw [norm_indicatorConstLp (p := 2) (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, mul_comm]

set_option maxHeartbeats 3700000 in
/-- A spatial indicator times an arbitrary L² time path has the same
representation in both Bochner spaces. -/
theorem slabSpatialSlices_spaceIndicator {T : ℝ} {s : Set Space} (hs : MeasurableSet s)
    (hm : (volume : Measure Space) s ≠ ∞) (c : TimeL2 T Space) :
    slabSpatialSlices T ((indicatorSpatialL2 hs hm).compLpL 2 (timeMeasure T) c) =
      indicatorConstLp 2 hs hm c := by
  let A := indicatorSpatialL2 hs hm
  let v := A.compLpL 2 (timeMeasure T) c
  let f : SlabFields T := (slabL2Slices T).symm v
  let V := (Prod.snd ⁻¹' s).indicator ((c : ℝ → Space) ∘ Prod.fst)
  have hV : AEStronglyMeasurable V ((timeMeasure T).prod (volume : Measure Space)) :=
    (Lp.aestronglyMeasurable c).comp_fst.indicator (measurable_snd hs)
  have hV_eq (t : ℝ) (x : Space) : V (t,x) = s.indicator (fun _ => c t) x := by
    by_cases hx : x ∈ s
    · have htx : (t,x) ∈ Prod.snd ⁻¹' s := hx
      rw [indicator_of_mem hx]
      exact indicator_of_mem htx _
    · have htx : (t,x) ∉ Prod.snd ⁻¹' s := hx
      rw [indicator_of_notMem hx]
      exact indicator_of_notMem htx _
  have hIf : (slabL2Slices T) f = v := (slabL2Slices T).apply_symm_apply _
  have hCmp : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), f (t,x) = V (t,x) := by
    have hRep := slabL2Slices_ae f
    rw [hIf] at hRep
    filter_upwards [hRep,A.coeFn_compLpL (μ := timeMeasure T) c] with t hf hA
    change v t = A (c t) at hA
    have hS : ∀ᵐ x ∂(volume : Measure Space), A (c t) x = s.indicator (fun _ => c t) x :=
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm)
    filter_upwards [hf,hS] with x hfx hAx
    rw [hV_eq,← hfx,hA,hAx]
  have hProduct : (f : ℝ × Space → Space) =ᵐ[(timeMeasure T).prod volume] V :=
    ae_eq_of_ae_ae_eq (Lp.aestronglyMeasurable f) hV hCmp
  have hSwap := (Measure.measurePreserving_swap (μ := (volume : Measure Space))
    (ν := timeMeasure T)).quasiMeasurePreserving.ae_eq_comp hProduct
  have hRepSpace := slabSpatialSlices_ae f
  rw [hIf] at hRepSpace
  change slabSpatialSlices T v = indicatorConstLp 2 hs hm c
  apply Lp.ext
  filter_upwards [hRepSpace, Measure.ae_ae_of_ae_prod hSwap,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := c)] with x hx hf hc
  apply Lp.ext
  rw [hc]
  by_cases hxS : x ∈ s
  · rw [indicator_of_mem hxS]
    filter_upwards [hx,hf] with t ht hw
    change f (t,x) = V (t,x) at hw
    rw [hV_eq,indicator_of_mem hxS] at hw
    exact ht.trans hw
  · rw [indicator_of_notMem hxS]
    filter_upwards [hx,hf,Lp.coeFn_zero (E := Space) (p := 2) (μ := timeMeasure T)] with t ht hw hz
    change f (t,x) = V (t,x) at hw
    change (0 : TimeL2 T Space) t = (0 : Space) at hz
    rw [hV_eq,indicator_of_notMem hxS] at hw
    exact ht.trans (hw.trans hz.symm)

end ChaplyginBlowup.TimeSobolev
