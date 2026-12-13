import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Absorb the local energy tail and apply Gronwall's inequality to the continuous energy traces in the higher-order estimate. -/
noncomputable section

open Set MeasureTheory

namespace ChaplyginBlowup.Acoustic

/-- The quantity on the left can include the spacetime local energy. Only
the instantaneous L² norm under the time integral needs continuity. -/
theorem acoustic_gronwall {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) {u W A : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hpos : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (huW : ∀ t ∈ Icc 0 T, u t ≤ W t) (hA : MonotoneOn A (Icc 0 T))
    (hi : ∀ t ∈ Icc 0 T, W t ≤ A t + β * (∫ s in (0:ℝ)..t, u s)) :
    W T ≤ A T * Real.exp (β*T) := by
  let c (t : ℝ) := max 0 (min T t)
  have hc (t : ℝ) : c t ∈ Icc 0 T := ⟨le_max_left ..,max_le hT (min_le_left ..)⟩
  let v (t : ℝ) := u (c t)
  have hv : Continuous v :=
    hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : v t = u t := by
    change u (max 0 (min T t)) = u t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let Φ (t : ℝ) := A T + β * (∫ s in (0:ℝ)..t, v s)
  have hΦ (t : ℝ) : HasDerivAt Φ (β * v t) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_mul β).const_add (A T)
  have hΦbound (t : ℝ) (ht : t ∈ Icc 0 T) : W t ≤ Φ t := by
    have hIn : (∫ s in (0:ℝ)..t, u s) = (∫ s in (0:ℝ)..t, v s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact (he s ⟨hs.1,hs.2.trans ht.2⟩).symm
    change W t ≤ A T + β * (∫ s in (0:ℝ)..t, v s)
    refine (hi t ht).trans ?_
    rw [hIn]
    exact add_le_add_left (hA ht (right_mem_Icc.mpr hT) ht.2) _
  have hΦpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ Φ t :=
    (hpos t ht).trans ((huW t ht).trans (hΦbound t ht))
  have hinit : ‖Φ 0‖ ≤ A T := by
    rw [Real.norm_of_nonneg (hΦpos 0 (left_mem_Icc.mpr hT))]
    simp [Φ]
  have hder (t : ℝ) (ht : t ∈ Ico 0 T) : ‖β*v t‖ ≤ β*‖Φ t‖ + 0 := by
    have hs : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    rw [he t hs, Real.norm_of_nonneg (mul_nonneg hβ (hpos t hs)), Real.norm_of_nonneg (hΦpos t hs), add_zero]
    exact mul_le_mul_of_nonneg_left ((huW t hs).trans (hΦbound t hs)) hβ
  have hΦcont : Continuous Φ := continuous_iff_continuousAt.mpr (fun t => (hΦ t).continuousAt)
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le hΦcont.continuousOn
    (fun t _ => (hΦ t).hasDerivWithinAt) hinit hder T (right_mem_Icc.mpr hT)
  rw [Real.norm_of_nonneg (hΦpos T (right_mem_Icc.mpr hT)),sub_zero,gronwallBound_ε0] at hGr
  exact (hΦbound T (right_mem_Icc.mpr hT)).trans hGr

theorem acoustic_absorb_and_gronwall {T C β δ : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hδ : C*δ ≤ 1/2)
    {u Y L A : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ u t) (huY : ∀ t ∈ Icc 0 T, u t ≤ Y t)
    (hL : ∀ t ∈ Icc 0 T, 0 ≤ L t) (hA : MonotoneOn A (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, Y t+L t ≤ C*(A t+δ*L t+β*(∫ s in (0:ℝ)..t, u s))) :
    Y T+L T ≤ (2*C)*A T*Real.exp ((2*C)*β*T) := by
  have hpre (t : ℝ) (ht : t ∈ Icc 0 T) :
      Y t+L t ≤ (2*C)*A t+((2*C)*β)*(∫ s in (0:ℝ)..t, u s) := by
    have habs := mul_le_mul_of_nonneg_right hδ (hL t ht)
    have hnon := (hpos t ht).trans (huY t ht)
    nlinarith only [h t ht,habs,hnon]
  exact acoustic_gronwall hT (by positivity : 0 ≤ (2*C)*β) hu hpos
    (fun t ht => (huY t ht).trans (le_add_of_nonneg_right (hL t ht)))
    (fun _ h₁ _ h₂ hle => mul_le_mul_of_nonneg_left (hA h₁ h₂ hle) (by positivity))
    hpre

end ChaplyginBlowup.Acoustic
