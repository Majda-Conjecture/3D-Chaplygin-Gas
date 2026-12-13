import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.MomentumTime

/-! Estimate the time derivatives of the coefficients in the energy identity, prove finiteness of the local energy of the smooth approximations, and absorb the small terms. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

theorem coefficientRate_bound {cMin cMax c dc B : ℝ} {dv q : Space} (p : ℝ) (h₀ : 0 < cMin)
    (hc : cMin ≤ c) (hC : c ≤ cMax) (ht : |dc| ≤ B) (hv : ‖dv‖ ≤ B) :
    |coefficientRate c dc dv q p| ≤ ((cMin^2)⁻¹+3*cMax^2+1)*B*(p^2+‖q‖^2) := by
  let Y := p^2+‖q‖^2
  have hpos := h₀.trans_le hc
  have hB := (abs_nonneg dc).trans ht
  have hA : |dc/c^2| ≤ (cMin^2)⁻¹*B := by
    rw [abs_div,abs_of_nonneg (sq_nonneg c),div_eq_inv_mul]
    exact mul_le_mul ((inv_le_inv₀ (sq_pos_of_pos hpos) (sq_pos_of_pos h₀)).mpr
      (pow_le_pow_left₀ h₀.le hc 2)) ht (abs_nonneg _) (by positivity)
  have hM : |3*c^2*dc| ≤ 3*cMax^2*B := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*c^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hC 2) (by norm_num)) ht (abs_nonneg _) (by positivity)
  have hyq : ‖q‖^2 ≤ Y := le_add_of_nonneg_left (sq_nonneg _)
  have hyp : p^2 ≤ Y := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : |-(dc/c^2)*‖q‖^2| ≤ (cMin^2)⁻¹*B*Y := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ‖q‖)]
    exact mul_le_mul hA hyq (sq_nonneg _) (by positivity)
  have h₂ : |3*c^2*dc*p^2| ≤ 3*cMax^2*B*Y := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg p)]
    exact mul_le_mul hM hyp (sq_nonneg _) (by positivity)
  have h₃ : |2*p*⟪dv,q⟫| ≤ B*Y := by
    have hxy : 2 * |p| * ‖q‖ ≤ Y := by dsimp only [Y]; nlinarith only [sq_nonneg (|p| - ‖q‖),sq_abs p]
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ (2*|p|)*(B*‖q‖) := mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (by positivity)
      _ = B*(2 * |p| * ‖q‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy hB
  have hsum := (abs_sub (-(dc/c^2)*‖q‖^2+3*c^2*dc*p^2) (2*p*⟪dv,q⟫)).trans
    (add_le_add (abs_add_le _ _) (le_refl _))
  rw [coefficientRate,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  change _ ≤ ((cMin^2)⁻¹+3*cMax^2+1)*B*Y
  have hY := (sq_nonneg p).trans hyp
  nlinarith only [hsum,h₁,h₂,h₃,mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg cMin)) hB) hY,
    mul_nonneg (mul_nonneg (sq_nonneg cMax) hB) hY,mul_nonneg hB hY]

/-- One L¹ radial envelope controls the whole coefficient contribution to the energy variation. -/
theorem spacetime_coefficientRate (τ : Measure ℝ) {cMin cMax : ℝ} (h₀ : 0 < cMin)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : Variables ℝ) (B : ℝ → ℝ)
    (hc : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax)
    (ht : ∀ᵐ z ∂τ.prod volume, |timePartial c z| ≤ B ‖z.2‖)
    (hv : ∀ᵐ z ∂τ.prod volume, ‖fderiv ℝ v z (1,0)‖ ≤ B ‖z.2‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    (∫⁻ z, ‖coefficientRate (c z) (timePartial c z) (fderiv ℝ v z (1,0)) (U.q z) (U.p z)‖ₑ ∂τ.prod volume) ≤
      ENNReal.ofReal ((cMin^2)⁻¹+3*cMax^2+1) *
      (2*eLpNorm B 1 (volume.restrict (Ioi 0))*(localEnergy τ U.size)^2) := by
  let C := (cMin^2)⁻¹+3*cMax^2+1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C*(ENNReal.ofReal (B ‖z.2‖)*‖U.size z‖ₑ^2) ∂τ.prod volume := by
      apply lintegral_mono_ae
      filter_upwards [hc,ht,hv] with z hz ht' hv'
      have hB := (abs_nonneg _).trans ht'
      have h := coefficientRate_bound (U.p z) h₀ hz.1 hz.2 ht' hv' (q := U.q z)
      have h' : _ ≤ C*(B ‖z.2‖*((U.p z)^2+‖U.q z‖^2+(U.radial z)^2)) := h.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (mul_nonneg hC hB))
      rw [U.size_enorm_square,← ENNReal.ofReal_mul hB,← ENNReal.ofReal_mul hC,← ofReal_norm,Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal h'
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (quadratic_envelope τ U.size hm hn) _

/-- The energy norm used in timewise pairing is bounded by the pointwise
time supremum on the very same interval, including its two endpoints. -/
theorem peakNorm_le_window {E : Type*} [NormedAddCommGroup E] (a T : ℝ) (F : SpaceTime → E) :
    peakNorm (volume.restrict (Icc a T)) F ≤ ⨆ t : Icc a T, eLpNorm (fun x => F (t,x)) 2 volume := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := T))] with t ht
  exact le_iSup (fun s : Icc a T => eLpNorm (fun x => F (s,x)) 2 volume) ⟨t,ht⟩

/-- A bounded spatially compact triple has finite LE for every finite time
measure. The small shells use their three-dimensional volume, including at
points where the potential has a nonzero value at the origin. -/
theorem localEnergy_finite_of_bounded_support {ι : Type*} [MeasurableSpace ι]
    (τ : Measure ι) [IsFiniteMeasure τ] (U : Variables ι) {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂τ, ∀ x : Space, |U.p (t,x)| ≤ M ∧ ‖U.q (t,x)‖ ≤ M ∧ |U.potential (t,x)| ≤ M)
    (hs : ∀ᵐ t ∂τ, ∀ x : Space, L < ‖x‖ → U.p (t,x) = 0 ∧ U.q (t,x) = 0 ∧ U.potential (t,x) = 0) :
    localEnergy τ U.size < ∞ := by
  let A := M^2*(2*L^2+1)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let C := ENNReal.ofReal (8*A) * (τ univ * ENNReal.ofReal (Real.pi*4/3))
  have hC : C < ∞ := by dsimp only [C]; finiteness
  have hj (j : ℤ) : ((weight j)⁻¹*shellL2 τ U.size j)^2 ≤ C := by
    let S := radius j
    have hS : 0 < S := radius_pos j
    have hs₀ : ENNReal.ofReal S ≠ 0 := (ENNReal.ofReal_pos.mpr hS).ne'
    have hcy : MeasurableSet (cylinder (ι := ι) j) := measurable_snd (shell_measurable j)
    have hvol : (τ.prod volume) (cylinder j) = τ univ * volume (shell j) := by
      rw [show cylinder (ι := ι) j = univ ×ˢ shell j by ext x; simp [cylinder],Measure.prod_prod]
    have hpoint : ∀ᵐ z ∂τ.prod volume, z ∈ cylinder j →
        (ENNReal.ofReal S)⁻¹*‖U.size z‖ₑ^2 ≤ ENNReal.ofReal (A/S^3) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,Measure.quasiMeasurePreserving_fst.ae hs] with z hm hzero
      intro hz
      have hr : S ≤ ‖z.2‖ := hz.1
      have hpos := hS.trans_le hr
      rw [U.size_enorm_square,← ENNReal.ofReal_inv_of_pos hS,← ENNReal.ofReal_mul (inv_nonneg.mpr hS.le)]
      apply ENNReal.ofReal_le_ofReal
      by_cases h : S ≤ L
      · obtain ⟨hp,hq,hu⟩ := hm z.2
        have hp2 : (U.p z)^2 ≤ M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
        have hq2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
        have hr' : |U.radial z| ≤ M/S := by
          rw [Variables.radial,abs_div,abs_of_nonneg (norm_nonneg _)]
          exact div_le_div₀ hM hu hS hr
        have hr2 : (U.radial z)^2 ≤ (M/S)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hr' 2
        calc
          _ ≤ S⁻¹*((M^2+M^2)+(M/S)^2) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp2 hq2) hr2) (inv_nonneg.mpr hS.le)
          _ = M^2*(2*S^2+1)/S^3 := by field_simp [hS.ne']; ring
          _ ≤ _ := by dsimp only [A]; gcongr
      · obtain ⟨hp,hq,hu⟩ := hzero z.2 ((lt_of_not_ge h).trans_le hr)
        simp only [Variables.radial,hp,hq,hu,norm_zero,zero_div,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,mul_zero]
        exact div_nonneg hA (pow_nonneg hS.le _)
    rw [mul_pow,← ENNReal.inv_pow,weight_square,shellL2,l2_square_integral]
    change (ENNReal.ofReal S)⁻¹*_ ≤ _
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hs₀)]
    calc
      _ ≤ ∫⁻ _ in cylinder j, ENNReal.ofReal (A/S^3) ∂τ.prod (volume : Measure Space) :=
        setLIntegral_mono_ae' hcy hpoint
      _ ≤ ENNReal.ofReal (A/S^3)*(τ univ*(ENNReal.ofReal (2*S)^3 * ENNReal.ofReal (Real.pi*4/3))) := by
        rw [setLIntegral_const,hvol]
        exact mul_le_mul_right (mul_le_mul_right (shell_volume j) _) _
      _ = _ := by
        have he : ENNReal.ofReal (A/S^3)*ENNReal.ofReal (2*S)^3 = ENNReal.ofReal (8*A) := by
          rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*S) 3,← ENNReal.ofReal_mul (div_nonneg hA (by positivity))]
          congr 1
          field_simp [hS.ne']
          ring
        change _ = ENNReal.ofReal (8*A)*(τ univ * ENNReal.ofReal (Real.pi*4/3))
        rw [← he]
        ac_rfl
  have hle : localEnergy τ U.size ≤ C ^ ((2:ℝ)⁻¹) := by
    apply iSup_le
    intro j
    exact (ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2:ℝ))).mpr (by simpa only [ENNReal.rpow_two] using hj j)
  exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne)

/-- Closing the two energy bounds after taking time and radius suprema.
The smallness threshold is independent of the data and of the time interval. -/
theorem absorb_energy {C η y initial source : ℝ} (hC : 1 ≤ C) (hη : 4*C*η ≤ 1)
    (hx : 0 ≤ initial) (hd : 0 ≤ source)
    (h : y^2 ≤ C*(initial^2 + η*y^2 + source*y)) : y ≤ 2*C*(initial+source) := by
  have hpos : 0 ≤ C := by linarith
  have hsmall := mul_le_mul_of_nonneg_right hη (sq_nonneg y)
  have hquad : y^2 ≤ 2*C*initial^2+2*C^2*source^2 := by
    nlinarith only [h,hsmall,sq_nonneg (y-2*C*source)]
  have hcmp := mul_nonneg (by linarith : 0 ≤ C-1) (mul_nonneg hpos (sq_nonneg initial))
  have hmix := mul_nonneg (sq_nonneg C) (mul_nonneg hx hd)
  by_contra! bad
  have hs := mul_self_lt_mul_self (by positivity : 0 ≤ 2*C*(initial+source)) bad
  nlinarith only [hs,hquad,hcmp,hmix,mul_nonneg (sq_nonneg C) (sq_nonneg initial),mul_nonneg (sq_nonneg C) (sq_nonneg source)]

end ChaplyginBlowup.Acoustic
