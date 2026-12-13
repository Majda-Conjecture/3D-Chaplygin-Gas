import ChaplyginBlowup.TimeL2Append

/-! Join spatial weak derivatives of genuine time L² sources. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.TimeSobolev

set_option maxHeartbeats 3000000 in
theorem exists_timeL2_spatialJets_append
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) {m : ℕ}
    (X : List Space → TimeL2 b (HilbertSpatialL2 E))
    (Y : List Space → TimeL2 d (HilbertSpatialL2 E))
    (hX : HasTimeL2SpatialWeakDerivativesTo m X) (hY : HasTimeL2SpatialWeakDerivativesTo m Y) :
    ∃ Z : List Space → TimeL2 (b+d) (HilbertSpatialL2 E),
      HasTimeL2SpatialWeakDerivativesTo m Z ∧
      (∀ l, (Z l : ℝ → HilbertSpatialL2 E) =ᵐ[timeMeasure b] (X l : ℝ → HilbertSpatialL2 E)) ∧
      ∀ l, (fun s : ℝ => Z l (b+s)) =ᵐ[timeMeasure d] (Y l : ℝ → HilbertSpatialL2 E) := by
  choose Z hL hR using fun l => exists_timeL2_append hb hd (X l) (Y l)
  refine ⟨Z,?_,hL,hR⟩
  intro l e hl
  let ν := (volume : Measure ℝ).restrict (Ioc b (b+d))
  let p (t : ℝ) := IsSpatialWeakDerivative e (Z l t) (Z (e::l) t)
  have hLocL : ∀ᵐ t ∂timeMeasure b, p t := by
    filter_upwards [hL l,hL (e::l),hX l e hl] with t h₁ h₂ h₃
    change IsSpatialWeakDerivative e (Z l t) (Z (e::l) t)
    rw [h₁,h₂]
    exact h₃
  have hLocR : ∀ᵐ s ∂timeMeasure d, p (b+s) := by
    filter_upwards [hR l,hR (e::l),hY l e hl] with s h₁ h₂ h₃
    change IsSpatialWeakDerivative e (Z l (b+s)) (Z (e::l) (b+s))
    rw [h₁,h₂]
    exact h₃
  have hShift := measurePreserving_timeMeasure_add b d
  have hGlobalR : ∀ᵐ t ∂ν, p t := by
    have hMap : (timeMeasure d).map (fun s => b+s) = ν := hShift.map_eq
    rw [← hMap]
    exact (measurableEmbedding_addLeft b).ae_map_iff.mpr hLocR
  change ∀ᵐ t ∂timeMeasure (b+d), p t
  rw [timeMeasure_append hb hd,ae_add_measure_iff]
  exact ⟨hLocL,hGlobalR⟩

end ChaplyginBlowup.TimeSobolev
