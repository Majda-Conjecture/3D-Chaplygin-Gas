import ChaplyginBlowup.SeedCorrectedInitialSobolev
import ChaplyginBlowup.FixedMachFamilyFromFiniteOuterUpdates
import ChaplyginBlowup.OuterOldWindowFromCorrection
import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Match a corrected seed's ordinary physical Fourier norms to the actual
weak derivative arrays used in the compact family. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

private theorem physical_transform_norm_le {s B : ℝ} {f : Space → ℝ}
    {U G : Sobolev.SpatialL2} (hf : HasNormAtMost s f B)
    (hr : (U : Space → ℂ) =ᵐ[volume] fun x => (f x : ℂ)) (hg : IsWeightedTransform s U G) : ‖G‖ ≤ B := by
  obtain ⟨V,H,hV,hH,hn⟩ := hf
  have he : U = V := Lp.ext (hr.trans hV.symm)
  subst V
  rwa [show G = H from Lp.ext (hg.trans hH.symm)]

theorem ExactOuterLayer.initialSize_le_of_initial_fourier
    {m n : ℕ} {μ z Vmax Cmax : ℝ} (h : ExactOuterLayer μ z n) (hVmax : 0 ≤ Vmax) (hCmax : 0 ≤ Cmax)
    (hv : ∀ i : Fin 3, HasNormAtMost m (fun x => h.flow.v 0 x i) Vmax)
    (hc : HasNormAtMost m (fun x => (h.flow.ρ 0 x)⁻¹-1) Cmax) :
    h.initialSize m ≤ 3*Vmax+Cmax := by
  let V (l : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (h.initialVelocity.values l)
  let C (l : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (h.initialSound.values l)
  let P (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  obtain ⟨G,hG,hSize⟩ := exists_spatialSobolevTraceSize_fourier m V (fun _ => (h.initialVelocity.spatial m))
  have hNorm (i : Fin 3) (t : Icc (0:ℝ) 1) : ‖G i t‖ ≤ Vmax := by
    refine physical_transform_norm_le (hv i) ?_ (hG i t)
    filter_upwards [(P i).coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (h.initialVelocity.values []),
      h.initialVelocity.represents []] with x hx hr
    change (P i).compLpL 2 (volume : Measure Space) (h.initialVelocity.values []) x = _
    rw [hx,hr]
    rfl
  have hVel : ‖spatialSobolevTraceSize V m‖ ≤ 3*Vmax := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [hSize t,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ ∑ _i : Fin 3, Vmax^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hNorm i t) 2
      _ = 3*Vmax^2 := by simp
      _ ≤ _ := by nlinarith only [sq_nonneg Vmax]
  have hSound : ‖spatialSobolevTraceSize C m‖ ≤ Cmax := by
    apply (ContinuousMap.norm_le _ hCmax).mpr
    intro t
    obtain ⟨g,hg,hN⟩ := exists_scalarFourier_of_spatial_trace m C t (h.initialSound.spatial m)
    rw [hN,norm_norm]
    refine physical_transform_norm_le hc ?_ hg
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (h.initialSound.values []),
      h.initialSound.represents []] with x hx hr
    change Complex.ofRealCLM.compLpL 2 (volume : Measure Space) (h.initialSound.values []) x = _
    rw [hx,hr]
    rfl
  exact add_le_add hVel hSound

end ChaplyginBlowup.Acoustic
