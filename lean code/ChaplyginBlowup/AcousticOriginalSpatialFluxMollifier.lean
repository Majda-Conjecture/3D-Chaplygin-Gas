import ChaplyginBlowup.AcousticPhysicalSpatialFluxMollifier
import ChaplyginBlowup.SpatialMollifierSupport
import ChaplyginBlowup.ExteriorCutoff

/-! The auxiliary coefficient cutoff has no effect on the differentiated
commutator of the actual acoustic flux on a compactly supported input. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology Pointwise

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Fibre" => WithLp 2 (ℝ × Space)
local notation "L²" => HilbertSpatialL2 Fibre

set_option maxHeartbeats 3200000 in
/-- Apply the pure spatial derivative limit to the original two fluxes of
the same pressure and gradient pair after localizing the input in space. -/
theorem acousticFluxPair_derivative_timeL2_zero_of_common_support {T : ℝ} (hT : 0 ≤ T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} (hc : ContDiff ℝ 1 c)
    (hn : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    (hA : ∀ t, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ∞ (volume : Measure Space))
    {S : Set Space} (hS : IsCompact S) (e : Space) (u : TimeL2 T L²)
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, x ∉ S → u t x = 0) :
    let A t := spatialCoefficientL2 (hA t)
    let J (n : ℕ) := spatialMollifier (K := Fibre) n
    ∃ E : ℕ → TimeL2 T L²,
      (∀ n, ∀ᵐ t ∂timeMeasure T,
        IsSpatialWeakDerivative e (J n (A t (u t)) - A t (J n (u t))) (E n t)) ∧
      Tendsto E atTop (𝓝 0) := by
  intro A J
  obtain ⟨R,hR⟩ := hS.isBounded.exists_norm_le
  let d := max 1 (1+R)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  let χ := outerCutoff d
  have hχ := outerCutoff_smooth d
  have hχK := outerCutoff_compact hd
  have hOne : ∀ x ∈ Metric.closedBall (0 : Space) 1 + S, χ x = 1 := by
    rintro x ⟨y,hy,z,hz,rfl⟩
    apply outerCutoff_inner hd
    have hy' : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    exact (norm_add_le y z).trans ((add_le_add hy' (hR z hz)).trans (le_max_right _ _))
  let B (t : ℝ) (x : Space) := χ x • acousticFluxPairMap (c (t,x)) (v (t,x))
  have hB (t : ℝ) : MemLp (B t) ∞ (volume : Measure Space) := by
    have hF : Continuous (fun x : Space => acousticFluxPairMap (c (t,x)) (v (t,x))) :=
      (acousticFluxPairMap_contDiff hc hn hv).continuous.comp (continuous_const.prodMk continuous_id)
    have hC : Continuous (B t) := hχ.continuous.smul hF
    have hs : HasCompactSupport (B t) :=
      hχK.smul_right (f' := fun x : Space => acousticFluxPairMap (c (t,x)) (v (t,x)))
    exact hC.memLp_of_hasCompactSupport (μ := (volume : Measure Space)) (p := ∞) hs
  obtain ⟨M,Me,hM,_,hW,hDerivative,hLimit⟩ :=
    acousticCutFluxPair_derivative_timeL2_zero hT hc hn hv (hχ.of_le (by simp)) hχK e u
  have hM' (t : ℝ) (ht : t ∈ Icc 0 T) : M t = spatialCoefficientL2 (hB t) := by
    apply ContinuousLinearMap.ext
    intro w
    apply Lp.ext
    filter_upwards [hM t ht w,spatialCoefficientL2_ae (hB t) w] with x h₁ h₂
    change M t w x = B t x (w x) at h₁
    exact h₁.trans h₂.symm
  refine ⟨fun n => boundedL2Multiplier (hW n) u,?_,hLimit⟩
  intro n
  filter_upwards [hDerivative n,hu,ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
    with t ht hu₀ htI
  have hI := Ioc_subset_Icc_self htI
  have he : J n (A t (u t)) - A t (J n (u t)) =
      J n (M t (u t)) - M t (J n (u t)) := by
    rw [hM' t hI]
    apply spatialMollifier_coefficientError_eq_of_support n (hA t) (hB t) _ (u t) hu₀
    intro x hx
    change acousticFluxPairMap (c (t,x)) (v (t,x)) = χ x • acousticFluxPairMap (c (t,x)) (v (t,x))
    rw [hOne x hx]
    exact (one_smul ℝ (acousticFluxPairMap (c (t,x)) (v (t,x)))).symm
  rw [he]
  exact ht

end ChaplyginBlowup.Acoustic
