import ChaplyginBlowup.DyadicDecay

/-! Apply Tonelli's theorem on the spacetime cylinder I × A_R to integrate the kernel estimate at each time. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

private theorem square_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (f : α → E) (μ : Measure α) :
    (eLpNorm f 2 μ)^2 = ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num))

variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι) [SFinite τ]
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem shellL2_square (j : ℤ) {U : ι × Space → E}
    (hU : AEStronglyMeasurable U (τ.prod volume)) :
    (shellL2 τ U j)^2 = ∫⁻ t, (eLpNorm (fun x => U (t,x)) 2 (volume.restrict (shell j)))^2 ∂τ := by
  have hc : cylinder (ι := ι) j = univ ×ˢ shell j := by ext p; simp [cylinder]
  rw [shellL2, square_norm, hc, setLIntegral_prod _ (hU.enorm.pow_const (2:ℕ)).restrict, Measure.restrict_univ]
  simp_rw [square_norm]

theorem shellL2_of_timewise {i j : ℤ} {U : ι × Space → E} {H : ι × Space → F} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hU : AEStronglyMeasurable U (τ.prod volume))
    (hH : AEStronglyMeasurable H (τ.prod volume))
    (ht : ∀ᵐ t ∂τ, eLpNorm (fun x => U (t,x)) 2 (volume.restrict (shell j)) ≤
      C * eLpNorm (fun x => H (t,x)) 2 (volume.restrict (shell i))) :
    shellL2 τ U j ≤ C * shellL2 τ H i := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, shellL2_square τ j hU, shellL2_square τ i hH,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [ht] with t h
  simpa only [ENNReal.rpow_two, mul_pow] using ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 2)

def spacetimeIntegral (i : ℤ) (H : ι × Space → Space) (p : ι × Space) : Space :=
  shellIntegral i (fun y => H (p.1,y)) p.2

theorem spacetimeIntegral_measurable (i : ℤ) {H : ι × Space → Space} (hH : Measurable H) :
    StronglyMeasurable (spacetimeIntegral i H) := by
  let integrand (p : (ι × Space) × Space) :=
    fderiv ℝ (gradient Newtonian.potential) (p.1.2-p.2) (H (p.1.1,p.2))
  have hD : Measurable (fun p : (ι × Space) × Space =>
      fderiv ℝ (gradient Newtonian.potential) (p.1.2-p.2)) :=
    (measurable_fderiv ℝ _).comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hc : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable integrand := hc.measurable.comp
    (hD.prodMk (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  exact hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (shell i))

/-- Estimate the integral of the Hessian kernel over the full time interval for a pair of nonadjacent annuli. -/
theorem spacetime_kernel_decay {i j : ℤ} (hsep : i+2 ≤ j ∨ j+2 ≤ i) {H : ι × Space → Space}
    (hH : Measurable H) :
    shellL2 τ (spacetimeIntegral i H) j ≤
      ENNReal.ofReal ((256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3) * shellL2 τ H i := by
  apply shellL2_of_timewise τ (i := i) (j := j) (U := spacetimeIntegral i H) (H := H) ENNReal.ofReal_ne_top
    (spacetimeIntegral_measurable i hH).aestronglyMeasurable hH.stronglyMeasurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  let h : Space → Space := fun y => H (t,y)
  have hm : Measurable h := hH.comp (measurable_const.prodMk measurable_id)
  change eLpNorm (shellIntegral i h) 2 (volume.restrict (shell j)) ≤
    ENNReal.ofReal ((256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3) * eLpNorm h 2 (volume.restrict (shell i))
  exact off_diagonal_decay (i := i) (j := j) (H := h) hsep hm.stronglyMeasurable.aestronglyMeasurable

theorem spacetime_far_sum (i : ℤ) {H : ι × Space → Space} (hH : Measurable H) :
    (∑' j : ℤ, if i+2 ≤ j ∨ j+2 ≤ i then weight j * shellL2 τ (spacetimeIntegral i H) j else 0) ≤
      ENNReal.ofReal (256/3 : ℝ) * (7/3 : ℝ≥0∞) * (weight i * shellL2 τ H i) :=
  sum_far_bounds i _ _ fun _ h => spacetime_kernel_decay τ h hH

end ChaplyginBlowup.Dyadic
