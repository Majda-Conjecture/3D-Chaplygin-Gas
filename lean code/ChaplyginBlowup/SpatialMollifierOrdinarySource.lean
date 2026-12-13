import ChaplyginBlowup.SpatialMollifierClosedAnnularSource

/-! Strong convergence of the actual pure spatial convolution in the
ordinary acoustic source norm, with only time integrability of the input. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Dyadic

open Acoustic Helmholtz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Approximate the actual ordinary source without smoothing time, using
its spatial L² norm integrable in time. -/
theorem spatiallyMollify_ordinaryNorm_error_zero {τ : Measure ℝ} [SFinite τ]
    {F : SpaceTime → E} (hF : AEStronglyMeasurable F (τ.prod volume))
    (hSource : ordinaryNorm τ F ≠ ⊤) :
    Tendsto (fun n => ordinaryNorm τ (spatiallyMollify n F-F)) atTop (𝓝 0) := by
  let U (t : ℝ) := eLpNorm (fun x => F (t,x)) 2 volume
  let J (n : ℕ) := spatiallyMollify n F-F
  let A (n : ℕ) (t : ℝ) := eLpNorm (fun x => J n (t,x)) 2 volume
  have hA (n : ℕ) : AEMeasurable (A n) τ :=
    aemeasurable_slice_l2 ((aestronglyMeasurable_spatiallyMollify n hF).sub hF)
  have hFin : ∀ᵐ t ∂τ, U t < ⊤ := ae_lt_top' (aemeasurable_slice_l2 hF) hSource
  have hInput : ∀ᵐ t ∂τ, MemLp (fun x => F (t,x)) 2 volume := by
    filter_upwards [hF.prodMk_left,hFin] with t ht hNorm
    exact ⟨ht,hNorm⟩
  have hDom : ∀ᵐ t ∂τ, (∀ n, A n t ≤ 2*U t) ∧ Tendsto (fun n => A n t) atTop (𝓝 0) := by
    filter_upwards [hInput] with t ht
    let u := ht.toLp (fun x => F (t,x))
    have hu : U t = ‖u‖ₑ := (eLpNorm_congr_ae ht.coeFn_toLp.symm).trans (Lp.enorm_def u).symm
    have he (n : ℕ) : A n t = ‖spatialMollifier n u-u‖ₑ :=
      eLpNorm_spatiallyMollify_sub_of_slice n F t u ht.coeFn_toLp
    constructor
    · intro n
      rw [hu,he]
      calc
        _ ≤ ‖spatialMollifier n u‖ₑ+‖u‖ₑ := enorm_sub_le ..
        _ ≤ ‖u‖ₑ+‖u‖ₑ := add_le_add_left
          (enorm_le_iff_norm_le.mpr (spatialMollifier_norm_apply_le n u)) _
        _ = _ := (two_mul _).symm
    · simp_rw [he]
      have h := ((spatialMollifier_tendsto u).sub_const u).enorm
      simpa only [sub_self,enorm_zero] using h
  have hI : (∫⁻ t, 2*U t ∂τ) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hSource
  change Tendsto (fun n => ∫⁻ t, A n t ∂τ) atTop (𝓝 0)
  simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence'
    (f := fun _ : ℝ => (0 : ℝ≥0∞)) (fun t => 2*U t) hA
    (fun n => hDom.mono fun _ ht => ht.1 n) hI (hDom.mono fun _ ht => ht.2)

end ChaplyginBlowup.Dyadic
