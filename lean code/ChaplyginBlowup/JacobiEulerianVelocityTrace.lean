import ChaplyginBlowup.CompactL2Curve
import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.TimeBochnerWeakDerivative
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! The physical velocity trace is continuous in Lebesgue L² under the
actual time-dependent inverse flow and the positive mass factor. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5900000 in
theorem continuousOn_eulerianVelocity_of_labelTrace {T : ℝ}
    (X Y : SpaceTime → Space) {a : SpaceTime → ℝ}
    (hX : ContinuousOn X (Icc 0 T ×ˢ (univ : Set Space)))
    (hY : ContinuousOn Y (Icc 0 T ×ˢ (univ : Set Space)))
    (ha : ContinuousOn a (Icc 0 T ×ˢ (univ : Set Space)))
    (hXY : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x)
    (hYm : ∀ t ∈ Icc 0 T, Measure.QuasiMeasurePreserving (fun x : Space => Y (t,x))
      (volume : Measure Space) volume)
    (P : ℝ → SpatialL2 →L[ℝ] SpatialL2) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ t ∈ Icc 0 T, ‖P t‖ ≤ C)
    (hRep : ∀ t ∈ Icc 0 T, ∀ q : SpatialL2,
      (P t q : Space → Space) =ᵐ[volume] fun x => a (t,x) • q (Y (t,x)))
    {u : ℝ → SpatialL2} (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t => P t (u t)) (Icc 0 T) := by
  let I := Icc (0:ℝ) T
  have hTest (φ : SpatialTest Space) : ContinuousOn (fun t => P t (spatialTestL2 φ)) I := by
    let K := X '' (I ×ˢ tsupport (φ : Space → Space))
    have hK : IsCompact K := (isCompact_Icc.prod φ.hasCompactSupport.isCompact).image_of_continuousOn
      (hX.mono (prod_mono Subset.rfl (subset_univ _)))
    let F (z : SpaceTime) := a z • φ (Y z)
    have hF : ContinuousOn F (I ×ˢ K) :=
      (ha.mono (prod_mono Subset.rfl (subset_univ _))).smul
        (φ.continuous.comp_continuousOn (hY.mono (prod_mono Subset.rfl (subset_univ _))))
    have hZ (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : F (t,x) = 0 := by
      have h : φ (Y (t,x)) = 0 := Function.notMem_support.mp (fun h =>
        hx ⟨(t,Y (t,x)),⟨ht,subset_tsupport _ h⟩,hXY t ht x⟩)
      simp [F,h]
    have hEq (t : ℝ) (ht : t ∈ I) : (P t (spatialTestL2 φ) : Space → Space) =ᵐ[volume]
        fun x => F (t,x) := by
      have hq := hRep t ht (spatialTestL2 φ)
      have hφ : ∀ᵐ x ∂(volume : Measure Space), spatialTestL2 φ (Y (t,x)) = φ (Y (t,x)) := by
        exact (hYm t ht).ae (spatialTestL2_ae φ)
      filter_upwards [hq,hφ] with x h₁ h₂
      rw [h₁,h₂]
    exact Sobolev.continuousOn_spatialL2_of_common_support isCompact_Icc hK hF hZ hEq
  have hL (q : SpatialL2) : ContinuousOn (fun t => P t q) I := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let r := ε/(4*(C+1))
    have hr : 0 < r := div_pos hε (by positivity)
    obtain ⟨φ,hφ⟩ := Metric.denseRange_iff.1 denseRange_spatialTestL2 q r hr
    let g := spatialTestL2 φ
    have hq : ‖q-g‖ < r := by simpa only [dist_eq_norm] using hφ
    obtain ⟨δ,hδ,hContinuous⟩ := Metric.continuousWithinAt_iff.1 (hTest φ s hs) (ε/2) (by positivity)
    refine ⟨δ,hδ,fun t ht hDist => ?_⟩
    have h1 (t : ℝ) (ht : t ∈ I) : dist (P t q) (P t g) < ε/4 := by
      rw [dist_eq_norm,← map_sub]
      apply ((P t).le_of_opNorm_le (hP t ht) (q-g)).trans_lt
      have hM := mul_le_mul_of_nonneg_left hq.le hC
      have hCr : C*r < ε/4 := by
        have hLt := mul_lt_mul_of_pos_right (lt_add_one C) hr
        have hR : (C+1)*r = ε/4 := by
          dsimp only [r]
          field_simp [show C+1 ≠ 0 by positivity] <;> ring
        rw [hR] at hLt
        exact hLt
      exact hM.trans_lt hCr
    have hm := hContinuous ht hDist
    have hCs := h1 s hs
    have hCt := h1 t ht
    have hTri := dist_triangle (P t q) (P t g) (P s q)
    have hTri' := dist_triangle (P t g) (P s g) (P s q)
    rw [dist_comm (P s g) (P s q)] at hTri'
    linarith only [hm,hCs,hCt,hTri,hTri']
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := Metric.continuousWithinAt_iff.1 (hu s hs)
    (ε/(2*(C+1))) (by positivity)
  obtain ⟨δ',hδ',h₂⟩ := Metric.continuousWithinAt_iff.1 (hL (u s) s hs) (ε/2) (by positivity)
  refine ⟨min δ δ',lt_min hδ hδ',fun t ht hDist => ?_⟩
  have hTri := dist_triangle (P t (u t)) (P t (u s)) (P s (u s))
  have he := h₂ ht (hDist.trans_le (min_le_right _ _))
  have hD : dist (P t (u t)) (P t (u s)) < ε/2 := by
    have h := h₁ ht (hDist.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h ⊢
    rw [← map_sub]
    apply ((P t).le_of_opNorm_le (hP t ht) _).trans_lt
    have hBound := mul_le_mul_of_nonneg_left h.le hC
    refine hBound.trans_lt ?_
    have hp : 0 < ε/(2*(C+1)) := by positivity
    have hLt := mul_lt_mul_of_pos_right (lt_add_one C) hp
    have hr : (C+1)*(ε/(2*(C+1))) = ε/2 := by
      field_simp [show C+1 ≠ 0 by positivity] <;> ring
    rwa [hr] at hLt
  linarith only [hTri,he,hD]

end ChaplyginBlowup.Acoustic
