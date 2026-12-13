import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A dominated limit of derivatives differentiates the same continuous
slab trajectory, including the one-sided values at both endpoints. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5600000 in
theorem hasDerivWithinAt_trace_of_dominated_derivatives {T C : ℝ} (hT : 0 ≤ T)
    (u g : ℕ → ℝ → E) (U D : Trace T E)
    (hd : ∀ n t, t ∈ Icc 0 T → HasDerivWithinAt (u n) (g n t) (Icc 0 T) t)
    (hg : ∀ n, ContinuousOn (g n) (Icc 0 T))
    (hB : ∀ n t, t ∈ Icc 0 T → ‖g n t‖ ≤ C)
    (hU : ∀ t : Icc (0:ℝ) T, Tendsto (fun n => u n t) atTop (𝓝 (U t)))
    (hD : ∀ t : Icc (0:ℝ) T, Tendsto (fun n => g n t) atTop (𝓝 (D t))) :
    ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT U) (D t) (Icc 0 T) t := by
  let I := Icc (0:ℝ) T
  let t₀ : I := ⟨0,le_rfl,hT⟩
  let p (t : ℝ) := projIcc 0 T hT t
  let d (t : ℝ) := D (p t)
  let z (n : ℕ) (t : ℝ) := g n (p t)
  have hp (t : ℝ) (ht : t ∈ I) : p t = ⟨t,ht⟩ := projIcc_of_mem hT ht
  have hc : Continuous d := D.continuous.comp continuous_projIcc
  have hz (n : ℕ) : Continuous (z n) := by
    exact (continuousOn_iff_continuous_restrict.mp (hg n)).comp continuous_projIcc
  have hIntegral (t : I) : (∫ s in 0..(t:ℝ), d s) = U t-U t₀ := by
    let μ := (volume : Measure ℝ).restrict (Ioc 0 (t:ℝ))
    have hLimit : Tendsto (fun n => ∫ s, z n s ∂μ) atTop (𝓝 (∫ s, d s ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => C)
      · exact fun n => (hz n).aestronglyMeasurable
      · exact integrableOn_const (by simp [Real.volume_Ioc])
      · exact fun n => Eventually.of_forall (fun s => hB n (p s) (p s).property)
      · exact Eventually.of_forall (fun s => hD (p s))
    have hEq (n : ℕ) : (∫ s, z n s ∂μ) = u n t-u n 0 := by
      rw [← intervalIntegral.integral_of_le t.property.1]
      have hSub : Icc 0 (t:ℝ) ⊆ Icc 0 T := Icc_subset_Icc le_rfl t.property.2
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1
      · intro s hs
        exact (hd n s (hSub hs)).continuousWithinAt.mono hSub
      · intro s hs
        have h : s ∈ I := hSub (Ioo_subset_Icc_self hs)
        have hn : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le t.property.2)
        simpa only [z,hp s h] using ((hd n s h).hasDerivAt hn).hasDerivWithinAt (s := Ioi s)
      · exact (hz n).intervalIntegrable _ _
    simp only [hEq] at hLimit
    rw [intervalIntegral.integral_of_le t.property.1]
    exact tendsto_nhds_unique hLimit ((hU t).sub (hU t₀))
  let V (s : ℝ) := U t₀ + ∫ r in 0..s, d r
  have hV (s : I) : V s = U s := by
    dsimp only [V]
    rw [hIntegral]
    abel
  intro t
  have hRate : HasDerivAt V (D t) t := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (t:ℝ))
      (hc.stronglyMeasurableAtFilter volume (𝓝 (t:ℝ))) hc.continuousAt).const_add (U t₀)
    simpa only [d,hp _ t.property,Subtype.eta] using h
  apply hRate.hasDerivWithinAt.congr
  · intro s hs
    change U (p s) = V s
    rw [hp s hs]
    exact (hV ⟨s,hs⟩).symm
  · change U (p t) = V t
    rw [hp _ t.property,Subtype.eta]
    exact (hV t).symm

end ChaplyginBlowup.TimeSobolev
