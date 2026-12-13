import ChaplyginBlowup.Equation
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Spacetime annuli, the local energy norm, and its dual source norm. Both norms may take the value ∞. -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Dyadic

def radius (j : ℤ) : ℝ := (2:ℝ)^j

theorem radius_pos (j : ℤ) : 0 < radius j := zpow_pos (by norm_num) _

theorem radius_succ (j : ℤ) : radius (j+1) = 2 * radius j := by
  simp [radius, zpow_add₀, mul_comm]

def shell (j : ℤ) : Set Space := (fun x : Space => ‖x‖) ⁻¹' Ico (radius j) (radius (j+1))

theorem shell_measurable (j : ℤ) : MeasurableSet (shell j) := continuous_norm.measurable measurableSet_Ico

theorem exists_shell {x : Space} (hx : x ≠ 0) : ∃ j, x ∈ shell j :=
  exists_mem_Ico_zpow (norm_pos_iff.mpr hx) (show (1:ℝ) < 2 by norm_num)

theorem shell_disjoint : Pairwise (Disjoint on shell) := by
  have hmono : Monotone radius := fun _ _ hj => zpow_le_zpow_right₀ (by norm_num) hj
  refine fun i j h => Set.disjoint_left.mpr fun x hi hj => ?_
  change radius i ≤ ‖x‖ ∧ ‖x‖ < radius (i+1) at hi
  change radius j ≤ ‖x‖ ∧ ‖x‖ < radius (j+1) at hj
  rcases lt_or_gt_of_ne h with hij | hji
  · exact (not_lt_of_ge ((hmono (by omega : i+1 ≤ j)).trans hj.1)) hi.2
  · exact (not_lt_of_ge ((hmono (by omega : j+1 ≤ i)).trans hi.1)) hj.2

/-- The distance between nonadjacent annuli has a positive lower bound used in the off-diagonal kernel estimate. -/
theorem shell_distance {i j : ℤ} (hij : i+2 ≤ j) {x y : Space} (hx : x ∈ shell j)
    (hy : y ∈ shell i) : radius j / 2 ≤ ‖x-y‖ := by
  have hmono : Monotone radius := fun _ _ h => zpow_le_zpow_right₀ (by norm_num) h
  have hij' : 2 * radius (i+1) ≤ radius j := by
    rw [← radius_succ]
    exact hmono (by omega)
  change radius j ≤ ‖x‖ ∧ _ at hx
  change _ ∧ ‖y‖ < radius (i+1) at hy
  linarith [norm_sub_norm_le x y]

variable {ι : Type*} [MeasurableSpace ι]
def cylinder (j : ℤ) : Set (ι × Space) := Prod.snd ⁻¹' shell j

private theorem cylinders_full (τ : Measure ι) :
    (⋃ j : ℤ, cylinder (ι := ι) j) =ᵐ[τ.prod volume] univ := by
  apply eventuallyEq_univ.mpr
  have h : ∀ᵐ p ∂τ.prod (volume : Measure Space), p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))
  filter_upwards [h] with p hp
  exact mem_iUnion.mpr (exists_shell hp)

def weight (j : ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (radius j))

theorem weight_ne_zero (j : ℤ) : weight j ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (radius_pos j))).ne'

variable {E : Type*} [NormedAddCommGroup E]

def shellL2 (τ : Measure ι) (U : ι × Space → E) (j : ℤ) : ℝ≥0∞ :=
  eLpNorm U 2 ((τ.prod volume).restrict (cylinder j))

def localEnergy (τ : Measure ι) (U : ι × Space → E) : ℝ≥0∞ :=
  ⨆ j : ℤ, (weight j)⁻¹ * shellL2 τ U j

def sourceNorm (τ : Measure ι) (H : ι × Space → E) : ℝ≥0∞ :=
  ∑' j : ℤ, weight j * shellL2 τ H j

theorem shell_le_localEnergy (τ : Measure ι) (U : ι × Space → E) (j : ℤ) :
    shellL2 τ U j ≤ weight j * localEnergy τ U := by
  calc
    shellL2 τ U j = weight j * ((weight j)⁻¹ * shellL2 τ U j) :=
      (ENNReal.mul_inv_cancel_left (weight_ne_zero j) ENNReal.ofReal_ne_top).symm
    _ ≤ _ := mul_le_mul_right (le_iSup (fun i : ℤ => (weight i)⁻¹ * shellL2 τ U i) j) _

/-- The integral of the absolute value of the spacetime pairing is bounded by the product of the two annular norms with constant one. -/
theorem absolute_pairing_bound [InnerProductSpace ℝ E] (τ : Measure ι) {U H : ι × Space → E}
    (hU : AEStronglyMeasurable U (τ.prod volume)) (hH : AEStronglyMeasurable H (τ.prod volume)) :
    (∫⁻ p, ‖⟪U p,H p⟫‖ₑ ∂(τ.prod volume)) ≤ localEnergy τ U * sourceNorm τ H := by
  let f (p : ι × Space) := ‖⟪U p,H p⟫‖ₑ
  have hs (j : ℤ) : ∫⁻ p in cylinder j, f p ∂(τ.prod volume) ≤ shellL2 τ U j * shellL2 τ H j := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) (r := 1)
      (hU.restrict (s := cylinder j)) (hH.restrict (s := cylinder j)) (inner ℝ) 1
      (Eventually.of_forall (fun p => by simpa only [NNReal.coe_one, one_mul] using
        (norm_inner_le_norm (𝕜 := ℝ) (U p) (H p))))
    simpa only [f, shellL2, eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_one, one_mul] using h
  calc
    (∫⁻ p, f p ∂(τ.prod volume)) = ∫⁻ p in ⋃ j : ℤ, cylinder j, f p ∂(τ.prod volume) := by
      rw [setLIntegral_congr (cylinders_full τ), Measure.restrict_univ]
    _ ≤ ∑' j : ℤ, ∫⁻ p in cylinder j, f p ∂(τ.prod volume) := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℤ, localEnergy τ U * (weight j * shellL2 τ H j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      calc
        _ ≤ shellL2 τ U j * shellL2 τ H j := hs j
        _ ≤ (weight j * localEnergy τ U) * shellL2 τ H j := by gcongr; apply shell_le_localEnergy
        _ = _ := by ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left]; rfl

theorem pairing_integrable [InnerProductSpace ℝ E] (τ : Measure ι) {U H : ι × Space → E}
    (hU : AEStronglyMeasurable U (τ.prod volume)) (hH : AEStronglyMeasurable H (τ.prod volume))
    (hu : localEnergy τ U < ∞) (hh : sourceNorm τ H < ∞) :
    Integrable (fun p => ⟪U p,H p⟫) (τ.prod volume) :=
  ⟨AEStronglyMeasurable.inner (𝕜 := ℝ) hU hH,
    (absolute_pairing_bound τ hU hH).trans_lt (ENNReal.mul_lt_top hu hh)⟩

theorem pairing_bound [InnerProductSpace ℝ E] (τ : Measure ι) {U H : ι × Space → E}
    (hU : AEStronglyMeasurable U (τ.prod volume)) (hH : AEStronglyMeasurable H (τ.prod volume)) :
    ‖∫ p, ⟪U p,H p⟫ ∂(τ.prod volume)‖ₑ ≤ localEnergy τ U * sourceNorm τ H :=
  (enorm_integral_le_lintegral_enorm _).trans (absolute_pairing_bound τ hU hH)

end ChaplyginBlowup.Dyadic
