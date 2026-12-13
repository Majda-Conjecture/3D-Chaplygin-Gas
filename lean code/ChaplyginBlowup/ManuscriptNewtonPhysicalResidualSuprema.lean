import ChaplyginBlowup.SoundBackgroundOffShellResidual
import ChaplyginBlowup.AcousticFluxDerivatives

/-! The zero-order residual caps use the actual physical momentum and
relative mass equations, on the same slab as the Sobolev traces. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem manuscriptPhysicalResiduals_essSup_le_of_first_derivatives
    {T d D V A K : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) :
    let S := Ioo 0 T ×ˢ (univ : Set Space)
    (∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z) →
    (∀ z ∈ S, d ≤ c z ∧ c z ≤ D ∧ ‖v z‖ ≤ V ∧ ‖fderiv ℝ c z‖ ≤ A ∧ ‖fderiv ℝ v z‖ ≤ K) →
    eLpNorm (momentumResidual (fun y => (c y)⁻¹) v) ⊤ (slabVolume T) ≤
      ENNReal.ofReal (K*(1+V)+3*D*A) ∧
    eLpNorm (relativeMassResidual (fun y => (c y)⁻¹) v) ⊤ (slabVolume T) ≤
      ENNReal.ofReal (3*K+A*(1+V)/d) := by
  intro S hDiff hCaps
  have hS : ∀ᵐ z ∂slabVolume T, z ∈ S :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hAxes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : SpaceTime →L[ℝ] E) :
      ∑ i : Fin 3, ‖F (0,axis i)‖ ≤ 3*‖F‖ := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖F‖ := Finset.sum_le_sum fun i _ => by
        have hi : ‖(axis i : Space)‖ = 1 := by simp [axis,PiLp.norm_single]
        simpa only [Prod.norm_def,norm_zero,hi,max_eq_right zero_le_one,mul_one] using F.le_opNorm (0,axis i)
      _ = _ := by simp
  have hMat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {U : Space} (hU : ‖U‖ ≤ V) (F : SpaceTime →L[ℝ] E) : ‖F (1,U)‖ ≤ ‖F‖*(1+V) := by
    refine (F.le_opNorm (1,U)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Prod.norm_def,norm_one]
    exact max_le (by linarith only [hV]) (by linarith only [hU])
  constructor
  · apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hS] with z hz
    obtain ⟨hcz,hvz⟩ := hDiff z hz
    obtain ⟨hLo,hHi,hU,hAc,hKv⟩ := hCaps z hz
    have hPos := hd.trans_le hLo
    have hGrad : ‖spatialGradient c z‖ ≤ 3*A :=
      ((spatialGradient_axes_bound hcz).trans (hAxes (fderiv ℝ c z))).trans
        (mul_le_mul_of_nonneg_left hAc (by norm_num))
    have hAcc : ‖materialDerivative v v z‖ ≤ K*(1+V) :=
      (hMat hU (fderiv ℝ v z)).trans (mul_le_mul_of_nonneg_right hKv (by positivity))
    rw [momentumResidual_inv_sound_eq_soundResidual_fst hcz]
    change ‖materialDerivative v v z-c z • spatialGradient c z‖ ≤ _
    calc
      _ ≤ ‖materialDerivative v v z‖+‖c z • spatialGradient c z‖ := norm_sub_le _ _
      _ ≤ K*(1+V)+D*(3*A) := by
        rw [norm_smul,Real.norm_of_nonneg hPos.le]
        exact add_le_add hAcc (mul_le_mul hHi hGrad (norm_nonneg _) hD)
      _ = _ := by ring
  · apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hS] with z hz
    obtain ⟨_,hvz⟩ := hDiff z hz
    obtain ⟨hLo,_,hU,hAc,hKv⟩ := hCaps z hz
    have hPos := hd.trans_le hLo
    have hDiv : ‖spatialDivergence v z‖ ≤ 3*K :=
      ((divergence_spatial_bound hvz).trans (hAxes (fderiv ℝ v z))).trans
        (mul_le_mul_of_nonneg_left hKv (by norm_num))
    have hAcc : ‖materialDerivative v c z‖ ≤ A*(1+V) :=
      (hMat hU (fderiv ℝ c z)).trans (mul_le_mul_of_nonneg_right hAc (by positivity))
    have hA₀ : 0 ≤ A := (norm_nonneg _).trans hAc
    rw [relativeMassResidual_inv_sound_of_ne_zero hPos.ne']
    refine (norm_sub_le _ _).trans (add_le_add hDiv ?_)
    rw [norm_div,Real.norm_of_nonneg hPos.le]
    exact (div_le_div_of_nonneg_right hAcc hPos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hd hLo)

end ChaplyginBlowup.Acoustic
