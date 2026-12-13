import ChaplyginBlowup.ProjectionSource
import ChaplyginBlowup.FieldSourceLimits
import ChaplyginBlowup.OrdinarySource

/-! The variable-density gradient estimate follows from uniform `LE*` bounds for the Neumann iterates.
Pass to the mass projection by L² convergence at each time and lower semicontinuity. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ChaplyginBlowup.Helmholtz
open ChaplyginBlowup.Dyadic
variable {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)

/-- The `LE*` bound for the unweighted projection is independent of the time interval. -/
def sourceProjectionConstant : ℝ := decayConstant * (7/3)

theorem sourceProjectionConstant_nonneg : 0 ≤ sourceProjectionConstant :=
  mul_nonneg decayConstant_nonneg (by norm_num)

def annularDensityThreshold : ℝ := (2*(1+sourceProjectionConstant))⁻¹

theorem annularDensityThreshold_pos : 0 < annularDensityThreshold := by
  unfold annularDensityThreshold
  positivity [sourceProjectionConstant_nonneg]

theorem annularDensityThreshold_le_half : annularDensityThreshold ≤ 1/2 := by
  have hp : 0 < 2*(1+sourceProjectionConstant) := by positivity [sourceProjectionConstant_nonneg]
  rw [annularDensityThreshold, ← one_div, div_le_div_iff₀ hp (by norm_num)]
  linarith [sourceProjectionConstant_nonneg]

private theorem threshold_constant : sourceProjectionConstant * annularDensityThreshold ≤ 1/2 := by
  have hp : 0 < 2*(1+sourceProjectionConstant) := by positivity [sourceProjectionConstant_nonneg]
  rw [annularDensityThreshold, ← div_eq_mul_inv, div_le_div_iff₀ hp (by norm_num)]
  linarith

private theorem source_projection (F : ι → VelocityL2) (hF : AEStronglyMeasurable F τ) :
    fieldSourceNorm τ (fun t => projection volume (F t)) ≤
      ENNReal.ofReal sourceProjectionConstant * fieldSourceNorm τ F := by
  have h : ENNReal.ofReal (7/3 : ℝ) = (7/3 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3)]; norm_num
  simpa only [sourceProjectionConstant, ENNReal.ofReal_mul decayConstant_nonneg,h] using
    projection_source_bound τ F hF

private theorem multiply_source {a : ι → SmallCoefficient} {δ : ℝ}
    (hb : ∀ t, ∀ᵐ x ∂volume, ‖(a t).val x‖ ≤ δ) (F : ι → VelocityL2) :
    fieldSourceNorm τ (fun t => multiplyField (a t).val (F t)) ≤
      ENNReal.ofReal δ * fieldSourceNorm τ F := by
  have h (i : ℤ) (t : ι) : sectionSize i (multiplyField (a t).val (F t)) ≤
      ENNReal.ofReal δ * sectionSize i (F t) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    apply ae_restrict_of_ae
    filter_upwards [multiplyField_ae (a t).val (F t), hb t] with x hx ha
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  unfold fieldSourceNorm
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  have ht := (timeL2_mono τ (Eventually.of_forall fun t => h i t)).trans_eq
    (timeL2_const_mul τ ENNReal.ofReal_ne_top _)
  exact (mul_le_mul_right ht (weight i)).trans_eq (mul_left_comm _ _ _)

private theorem zero_source :
    fieldSourceNorm τ (fun _ : ι => (0 : VelocityL2)) = 0 := by
  have h (i : ℤ) : sectionSize i (0 : VelocityL2) = 0 := by
    unfold sectionSize
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (s := shell i) (Lp.coeFn_zero Space 2 volume)), eLpNorm_zero]
  simp [fieldSourceNorm,h,timeL2]

private theorem iteration_coefficient (X : ℝ≥0∞) :
    let K := ENNReal.ofReal sourceProjectionConstant
    let d := ENNReal.ofReal annularDensityThreshold
    K * (X + d * (X + ENNReal.ofReal (4*sourceProjectionConstant)*X)) ≤
      ENNReal.ofReal (4*sourceProjectionConstant)*X := by
  let K := sourceProjectionConstant
  let d := annularDensityThreshold
  have hK : 0 ≤ K := sourceProjectionConstant_nonneg
  have hd : 0 ≤ d := annularDensityThreshold_pos.le
  have hcoef : K*(1+d*(1+4*K)) ≤ 4*K := by
    have h₁ := mul_le_mul_of_nonneg_left annularDensityThreshold_le_half hK
    have h₂ := mul_le_mul_of_nonneg_left threshold_constant (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK)
    change K*d ≤ K*(1/2) at h₁
    change 4*K*(K*d) ≤ 4*K*(1/2) at h₂
    linarith only [h₁,h₂,hK]
  have he := mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) X
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add zero_le_one (by positivity [hd,hK]),
    ENNReal.ofReal_mul hd, ENNReal.ofReal_add zero_le_one (by positivity [hK]), ENNReal.ofReal_one] at he
  simpa only [mul_assoc,add_mul,one_mul] using he

/-- LE* estimate of the mass-weighted gradient under a fixed smallness threshold.
The proof does not assume the output already has a finite mixed norm. -/
theorem annular_gradient_bound {a : ι → SmallCoefficient} {A : ι × Space → ℝ}
    (hA : Measurable A) (ha : ∀ t, ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x))
    (hb : ∀ t, ∀ᵐ x ∂volume, ‖(a t).val x‖ ≤ annularDensityThreshold)
    {H : ι → VelocityL2} (hH : AEStronglyMeasurable H τ) :
    fieldSourceNorm τ (fun t => normalizedProjection (a t) (H t)) ≤
      ENNReal.ofReal (4*sourceProjectionConstant) * fieldSourceNorm τ H := by
  let v (n : ℕ) (t : ι) := (iterateMap (a t) (H t))^[n] 0
  obtain ⟨hm, ht⟩ := normalized_iteration hA ha hH
  apply fieldSourceNorm_le_of_tendsto τ (F := v) hm (Eventually.of_forall ht)
  intro n
  induction n with
  | zero =>
    change fieldSourceNorm τ (fun _ : ι => (0 : VelocityL2)) ≤ _
    rw [zero_source]
    exact bot_le
  | succ n ih =>
    let Y (t : ι) := multiplyField (a t).val (H t - v n t)
    have hY : AEStronglyMeasurable Y τ := measurable_multiply hA ha (hH.sub (hm n))
    have he (t : ι) : v (n+1) t = projection volume (H t + Y t) :=
      Function.iterate_succ_apply' _ _ _
    rw [show v (n+1) = (fun t => projection volume (H t + Y t)) from funext he]
    have h := (fieldSourceNorm_sub τ hH (hm n)).trans (add_le_add_right ih (fieldSourceNorm τ H))
    have hy := (multiply_source τ hb (fun t => H t - v n t)).trans (mul_le_mul_right h _)
    calc
      _ ≤ _ := source_projection τ _ (hH.add hY)
      _ ≤ _ := mul_le_mul_right (fieldSourceNorm_add τ hH hY) _
      _ ≤ _ := mul_le_mul_right (add_le_add_right hy (fieldSourceNorm τ H)) _
      _ ≤ _ := iteration_coefficient _

/-- The same gradient solves the equation with its physical density. -/
theorem annular_gradient_physical {ρ : ι → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {H : ι → VelocityL2} (hH : AEStronglyMeasurable H τ) :
    let a := fun t => densityCoefficient (ρ t) (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      ((hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half)
    let g := fun t => sourceGradient (a t) (H t)
    (∀ t, SolvesMassEquation (ρ t) (H t) (potentialOf (g t),(g t).val)) ∧
    AEStronglyMeasurable (fun t => (g t).val) τ ∧
    fieldSourceNorm τ (fun t => (g t).val) ≤ ENNReal.ofReal (4*sourceProjectionConstant) * fieldSourceNorm τ H := by
  let hs (t : ι) : AEMeasurable (ρ t) volume := (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have half (t : ι) : ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2 :=
    (hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  let a := fun t => densityCoefficient (ρ t) (hs t) (half t)
  let A (p : ι × Space) := relativeDensity (ρ p.1) p.2
  have he (t : ι) : ((a t).val : Space → ℝ) =ᵐ[volume] fun x => A (t,x) :=
    densityCoefficient_ae _ _ _
  have hm : Measurable A := (hρ.div (hρ.comp (measurable_fst.prodMk measurable_const))).sub_const 1
  have small (t : ι) : ∀ᵐ x ∂volume, ‖(a t).val x‖ ≤ annularDensityThreshold := by
    filter_upwards [he t,hb t] with x hx h
    rw [hx,Real.norm_eq_abs]
    exact h
  refine ⟨fun t => (solves_iff_physical (h₀ t) (hs t) (half t) _ _).mp
    (normalized_solves (potentialOf_mem (sourceGradient (a t) (H t)))), ?_, ?_⟩
  · exact measurable_normalized_gradient hm he hH
  · exact annular_gradient_bound τ hm he small hH

end ChaplyginBlowup.Helmholtz
