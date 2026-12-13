import ChaplyginBlowup.AcousticLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! For each fixed shell the actual pressure, weak gradient and Hardy
errors give the common local-energy limit without loss in the constant. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic

set_option maxHeartbeats 2800000 in
/-- Strong approximation of the real pressure, weak gradient and Hardy term
has one subsequence along which the actual size converges almost everywhere. -/
theorem exists_acoustic_size_subsequence_ae {τ : Measure ℝ} [SFinite τ]
    (U : Variables ℝ) (V : ℕ → Variables ℝ) :
    let μ := τ.prod (volume : Measure Space)
    U.Sobolev τ → (∀ n, (V n).Sobolev τ) →
    Tendsto (fun n => eLpNorm ((V n).p-U.p) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm ((V n).q-U.q) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm ((V n).radial-U.radial) 2 μ) atTop (𝓝 0) →
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᵐ z ∂μ, Tendsto (fun n => (V (m n)).size z) atTop (𝓝 (U.size z)) := by
  intro μ hU hV hp hq hr
  have h₂ : (2:ℝ≥0∞) ≠ 0 := by norm_num
  have hp' := tendstoInMeasure_of_tendsto_eLpNorm h₂
    (fun n => (hV n).p_meas) hU.p_meas hp
  have hq' := tendstoInMeasure_of_tendsto_eLpNorm h₂
    (fun n => (hV n).q_meas) hU.q_meas hq
  have hr' := tendstoInMeasure_of_tendsto_eLpNorm h₂
    (fun n => (hV n).radial_meas) hU.radial_meas hr
  obtain ⟨i,hi,hP⟩ := hp'.exists_seq_tendsto_ae
  obtain ⟨j,hj,hQ⟩ := (hq'.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,hVrad⟩ := (hr'.comp (hi.tendsto_atTop.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  let m (n : ℕ) := i (j (k n))
  have hm : Tendsto m atTop atTop := hi.tendsto_atTop.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)
  have hSize : ∀ᵐ z ∂μ, Tendsto (fun n => (V (m n)).size z) atTop (𝓝 (U.size z)) := by
    filter_upwards [hP,hQ,hVrad] with z hzP hzQ hzR
    have hP' : Tendsto (fun n => (V (m n)).p z) atTop (𝓝 (U.p z)) :=
      hzP.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)
    have hQ' : Tendsto (fun n => (V (m n)).q z) atTop (𝓝 (U.q z)) :=
      hzQ.comp hk.tendsto_atTop
    have hR' : Tendsto (fun n => (V (m n)).radial z) atTop (𝓝 (U.radial z)) := hzR
    exact (Real.continuous_sqrt.tendsto _).comp (((hP'.pow 2).add (hQ'.norm.pow 2)).add (hR'.pow 2))
  exact ⟨m,hm,hSize⟩

set_option maxHeartbeats 2800000 in
/-- Apply the manuscript's mixed estimate to a strong L² approximation
of the same three physical fields. The time trace is still evaluated
at every point of its original closed observation interval. -/
theorem mixed_bound_of_observation_l2_errors {a T : ℝ} (U : Variables ℝ) (V : ℕ → Variables ℝ)
    (endpoint : Icc a T → ℝ≥0∞) (obs : ℕ → Icc a T → ℝ≥0∞) {R : ℝ≥0∞} (bounds : ℕ → ℝ≥0∞) :
    let τ := (volume : Measure ℝ).restrict (Icc a T)
    let μ := τ.prod (volume : Measure Space)
    U.Sobolev τ → (∀ n, (V n).Sobolev τ) →
    (∀ t : Icc a T, Tendsto (fun n => obs n t) atTop (𝓝 (endpoint t))) →
    Tendsto (fun n => eLpNorm ((V n).p-U.p) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm ((V n).q-U.q) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm ((V n).radial-U.radial) 2 μ) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (⨆ t : Icc a T, obs n t) +
      localEnergy τ (V n).size ≤ bounds n) →
    Tendsto bounds atTop (𝓝 R) →
    (⨆ t : Icc a T, endpoint t) +
      localEnergy τ U.size ≤ R := by
  intro τ μ hU hV hTrace hp hq hr hBound hR
  obtain ⟨m,hm,hSize⟩ := exists_acoustic_size_subsequence_ae U V hU hV hp hq hr
  refine mixed_bound_of_observation_limit U (fun n => V (m n)) endpoint (fun n => obs (m n)) (fun n => bounds (m n))
    (fun n => (hV (m n)).size_meas) (fun t => (hTrace t).comp hm) (fun j => ?_)
    (hm.eventually hBound) (hR.comp hm)
  exact hSize.filter_mono (ae_mono Measure.restrict_le_self)

set_option maxHeartbeats 2800000 in
/-- Apply the manuscript's mixed estimate to a strong L² approximation
of the same three physical fields. The time trace is still evaluated
at every point of its original closed observation interval. -/
theorem mixed_bound_of_l2_errors {a T : ℝ} (U : Variables ℝ) (V : ℕ → Variables ℝ)
    {R : ℝ≥0∞} (bounds : ℕ → ℝ≥0∞) :
    let τ := (volume : Measure ℝ).restrict (Icc a T)
    let μ := τ.prod (volume : Measure Space)
    U.Sobolev τ → (∀ n, (V n).Sobolev τ) →
    (∀ t : Icc a T, Tendsto
      (fun n => eLpNorm (fun x : Space => (V n).kinetic (t,x)) 2 volume) atTop
      (𝓝 (eLpNorm (fun x : Space => U.kinetic (t,x)) 2 volume))) →
    Tendsto (fun n => eLpNorm ((V n).p-U.p) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm ((V n).q-U.q) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm ((V n).radial-U.radial) 2 μ) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (⨆ t : Icc a T, eLpNorm (fun x : Space => (V n).kinetic (t,x)) 2 volume) +
      localEnergy τ (V n).size ≤ bounds n) →
    Tendsto bounds atTop (𝓝 R) →
    (⨆ t : Icc a T, eLpNorm (fun x : Space => U.kinetic (t,x)) 2 volume) +
      localEnergy τ U.size ≤ R :=
  mixed_bound_of_observation_l2_errors U V
    (fun t => eLpNorm (fun x : Space => U.kinetic (t,x)) 2 volume)
    (fun n t => eLpNorm (fun x : Space => (V n).kinetic (t,x)) 2 volume) bounds

end ChaplyginBlowup.Acoustic
