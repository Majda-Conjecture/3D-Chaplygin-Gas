import ChaplyginBlowup.AcousticSpatialConvolutionWork

/-! A fixed spatial support for the actual mollified closed traces and
for the gradient of the same mollified potential. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace Pointwise

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

set_option maxHeartbeats 1200000 in
/-- Cutoff trace slices supported on a single compact spatial set give a
single compact range of supports after convolution. -/
theorem spatialConvolution_trace_common_support {T : ℝ} (hT : 0 ≤ T)
    (U : Trace T ScalarL2) (κ : ScalarTest) {K : Set Space} (hK : IsCompact K)
    (hU : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ K → U t x = 0) :
    let S := tsupport (κ : Space → ℝ) + K
    let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT U z.1 y) z.2
    IsCompact S ∧ (∀ t : ℝ, tsupport (fun x => p (t,x)) ⊆ S) ∧
      (∀ t : ℝ, ∀ x ∉ S, gradient (fun y => p (t,y)) x = 0) := by
  intro S p
  have hκ : IsCompact (tsupport (κ : Space → ℝ)) := κ.hasCompactSupport
  have hp (t : ℝ) : tsupport (fun x => p (t,x)) ⊆ S := by
    change tsupport (spatialConvolution κ (fun y => traceExtension hT U t y)) ⊆ S
    have hs : ∀ᵐ y ∂volume, y ∉ K → traceExtension hT U t y = 0 :=
      hU (projIcc 0 T hT t)
    exact tsupport_spatialConvolution_subset_of_ae_support κ hK hs
  refine ⟨hκ.add hK,hp,fun t x hx => ?_⟩
  have hd : fderiv ℝ (fun y => p (t,y)) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun hy => hx (hp t hy))
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_gradient_left,hd,zero_apply]

/-- The spatially convolved closed scalar trace has smooth slices. -/
theorem contDiff_spatialConvolution_trace_slice {T : ℝ} (hT : 0 ≤ T)
    (U : Trace T ScalarL2) (κ : ScalarTest) (t : ℝ) :
    ContDiff ℝ ∞ (spatialConvolution κ (fun y => traceExtension hT U t y)) :=
  spatialConvolution_smooth_of_locallyIntegrable κ
    ((Lp.memLp (traceExtension hT U t)).locallyIntegrable (by norm_num))

end ChaplyginBlowup.Acoustic
