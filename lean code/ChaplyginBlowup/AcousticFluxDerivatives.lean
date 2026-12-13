import ChaplyginBlowup.AcousticMollification
import ChaplyginBlowup.SpaceTimeApproximation

/-! The coefficient maps in the acoustic fluxes, their restrictions to interior time intervals, and their spatial derivatives. -/
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped ENNReal Topology ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

theorem vectorFluxMap_C1 {c : SpaceTime → ℝ} {v : SpaceTime → Space} {V : Set SpaceTime}
    (hc : ContDiffOn ℝ 1 c V) (hc₀ : ∀ z ∈ V, c z ≠ 0) (hv : ContDiffOn ℝ 1 v V) :
    ContDiffOn ℝ 1 (fun z => vectorFluxMap (c z) (v z)) V :=
  ((hc.inv hc₀).smul contDiffOn_const).sub (contDiffOn_const.smulRight hv)

theorem scalarFluxMap_C1 {c : SpaceTime → ℝ} {v : SpaceTime → Space} {V : Set SpaceTime}
    (hc : ContDiffOn ℝ 1 c V) (hv : ContDiffOn ℝ 1 v V) :
    ContDiffOn ℝ 1 (fun z => scalarFluxMap (c z) (v z)) V := by
  have hi : ContDiffOn ℝ 1 (fun z => innerSL ℝ (v z)) V :=
    (innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  exact ((hc.pow 3).smul contDiffOn_const).sub (hi.clm_comp contDiffOn_const)

/-- All observation times in the closed interior subinterval admit the same scales.
The full translated test kernel stays in the open time interval. -/
theorem smoothingKernel_inside {a b δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (a+δ) (b-δ), KernelTimeInside (smoothingKernel n) t (Ioo a b) := by
  filter_upwards [(tendsto_order.mp smoothingRadius_zero).2 δ hδ] with n hn t ht y hy
  rw [(smoothingKernel_properties n).2.2.2.2,mem_closedBall,dist_zero_right] at hy
  have hb : |y.1| < δ := (norm_fst_le y).trans_lt (hy.trans_lt hn)
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp hb
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem divergence_spatial_bound {V : SpaceTime → Space} {z : SpaceTime} (h : DifferentiableAt ℝ V z) :
    ‖divergence (fun x => V (z.1,x)) z.2‖ ≤ ∑ i : Fin 3, ‖fderiv ℝ V z (0,axis i)‖ := by
  obtain ⟨t,x⟩ := z
  have hs : HasFDerivAt (fun y => V (t,y)) ((fderiv ℝ V (t,x)).comp (inr ℝ ℝ Space)) x :=
    h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [divergence,hs.fderiv]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i))

theorem spatialGradient_axes_bound {u : SpaceTime → ℝ} {z : SpaceTime} (h : DifferentiableAt ℝ u z) :
    ‖spatialGradient u z‖ ≤ ∑ i : Fin 3, ‖fderiv ℝ u z (0,axis i)‖ := by
  let w := spatialGradient u z
  have expand : ∑ i : Fin 3, w i • axis i = w := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  have hcoord (i : Fin 3) : w i = fderiv ℝ u z (0,axis i) := by
    rw [← Newtonian.inner_axis]
    exact spatialGradient_inner h _
  change ‖w‖ ≤ _
  calc
    ‖w‖ = ‖∑ i : Fin 3, w i • axis i‖ := congrArg norm expand.symm
    _ ≤ ∑ i : Fin 3, ‖w i • axis i‖ := norm_sum_le ..
    _ = _ := by simp [norm_smul,hcoord,axis,PiLp.norm_single]

theorem l2_zero_of_finite_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure SpaceTime} (f : ℕ → SpaceTime → F) (g : Fin 3 → ℕ → SpaceTime → E)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (g i n) 2 μ) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, (∀ i, AEStronglyMeasurable (g i n) μ) ∧
      ∀ᵐ z ∂μ, ‖f n z‖ ≤ ∑ i, ‖g i n z‖) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ i : Fin 3, eLpNorm (g i n) 2 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs (Eventually.of_forall fun _ => bot_le)
  filter_upwards [h] with n hn
  let v (i : Fin 3) := fun z => ‖g i n z‖
  calc
    _ ≤ eLpNorm (∑ i, v i) 2 μ := eLpNorm_mono_ae_real (by simpa only [v,Finset.sum_apply] using hn.2)
    _ ≤ ∑ i, eLpNorm (v i) 2 μ := eLpNorm_sum_le (fun i _ => (hn.1 i).norm) (by norm_num)
    _ = _ := by simp only [v,eLpNorm_norm]

end ChaplyginBlowup.Acoustic
