import ChaplyginBlowup.ExteriorCutoff
import ChaplyginBlowup.AcousticTail

/-! For a homogeneous Sobolev representative, the cutoff scalar field and the gradient of the cutoff potential converge in both source norms. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open Helmholtz ChaplyginBlowup.Dyadic

namespace Variables
variable {ι : Type*}

def spatialCut (U : Variables ι) (R : ℝ) : Variables ι where
  p z := outerCutoff R z.2 * U.p z
  q z := outerCutoff R z.2 • U.q z + U.potential z • gradient (outerCutoff R) z.2
  potential z := outerCutoff R z.2 * U.potential z

/-- The error measures the differences of both physical fields. -/
def cutError (U : Variables ι) (R : ℝ) (z : ι × Space) : ℝ :=
  |(U.spatialCut R).p z - U.p z| + ‖(U.spatialCut R).q z - U.q z‖

theorem spatialCut_agrees {R : ℝ} (hR : 0 < R) (U : Variables ι) (z : ι × Space) (hz : ‖z.2‖ < R) :
    (U.spatialCut R).p z = U.p z ∧ (U.spatialCut R).q z = U.q z ∧ (U.spatialCut R).potential z = U.potential z := by
  simp [spatialCut,outerCutoff_inner hR hz.le,(outerCutoff_flat hR z.2 (Or.inl hz)).1]

theorem cutError_inner {R : ℝ} (hR : 0 < R) (U : Variables ι) (z : ι × Space) (hz : ‖z.2‖ < R) : cutError U R z = 0 := by
  obtain ⟨hp,hq,_⟩ := spatialCut_agrees hR U z hz
  simp [cutError,hp,hq]

theorem cutError_eventually (U : Variables ι) (z : ι × Space) :
    ∀ᶠ n : ℕ in atTop, cutError U ((n:ℝ)+1) z = 0 := by
  filter_upwards [outerCutoff_exhausts z.2] with n hn
  simp [cutError,spatialCut,hn.1,hn.2]

theorem cutError_meas [MeasurableSpace ι] {τ : Measure ι} {U : Variables ι} (h : U.Sobolev τ) (R : ℝ) :
    AEStronglyMeasurable (cutError U R) (τ.prod volume) := by
  have hm : AEStronglyMeasurable (fun z : ι × Space => outerCutoff R z.2) (τ.prod volume) :=
    ((outerCutoff_smooth R).continuous.measurable.comp (measurable_snd : Measurable (@Prod.snd ι Space))).aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun z : ι × Space => gradient (outerCutoff R) z.2) (τ.prod volume) :=
    ((smooth_gradient (outerCutoff_smooth R)).continuous.measurable.comp (measurable_snd : Measurable (@Prod.snd ι Space))).aestronglyMeasurable
  exact (((hm.mul h.p_meas).sub h.p_meas).norm).add
    ((((hm.smul h.q_meas).add (h.potential_meas.smul hg)).sub h.q_meas).norm)

theorem cutError_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (U : Variables ι) (R : ℝ), 0 < R → ∀ z : ι × Space,
      ‖cutError U R z‖ ≤ C * U.size z := by
  obtain ⟨K,hK,hder⟩ := outerCutoff_derivatives
  refine ⟨2+2*K,by positivity,?_⟩
  intro ι U R hR z
  let χ := outerCutoff R z.2
  let g := gradient (outerCutoff R) z.2
  have hχ := outerCutoff_range R z.2
  have hcoef : |χ-1| ≤ 1 := abs_le.mpr ⟨by dsimp [χ]; linarith [hχ.1],by dsimp [χ]; linarith [hχ.2]⟩
  have hrad : |U.potential z| * ‖g‖ ≤ 2*K*|U.radial z| := by
    by_cases hz : z.2 = 0
    · have hi : ‖z.2‖ < R := by simpa [hz] using hR
      simp [g,(outerCutoff_flat hR z.2 (Or.inl hi)).1,radial,hz]
    · have hr := norm_pos_iff.mpr hz
      have he : |U.radial z| * ‖z.2‖ = |U.potential z| := by
        rw [radial,abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
      calc
        _ = |U.radial z| * (‖z.2‖ * ‖g‖) := by rw [← mul_assoc,he]
        _ ≤ |U.radial z| * (2*K) := mul_le_mul_of_nonneg_left (hder R hR z.2).2.2 (abs_nonneg _)
        _ = _ := mul_comm _ _
  have hq : ‖χ • U.q z + U.potential z • g - U.q z‖ ≤ ‖U.q z‖ + 2*K*|U.radial z| := by
    have eqn : χ • U.q z + U.potential z • g - U.q z = (χ-1) • U.q z + U.potential z • g := by module
    rw [eqn]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    exact add_le_add ((mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_eq (one_mul _)) hrad
  have hP : |χ * U.p z - U.p z| ≤ |U.p z| := by
    rw [show χ * U.p z - U.p z = (χ-1)*U.p z by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans_eq (one_mul _)
  obtain ⟨hp,hQ,hr⟩ := U.components_le_size z
  rw [Real.norm_of_nonneg (show 0 ≤ cutError U R z from add_nonneg (abs_nonneg _) (norm_nonneg _))]
  change |χ * U.p z - U.p z| + ‖χ • U.q z + U.potential z • g - U.q z‖ ≤ _
  linarith only [hP,hq,hp,hQ,mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*K by positivity)]

theorem ordinary_mul {ι : Type*} [MeasurableSpace ι] (τ : Measure ι) (c : ℝ) (F : ι × Space → ℝ) :
    ordinaryNorm τ (c • F) = ‖c‖ₑ * ordinaryNorm τ F := by
  have e (t : ι) : eLpNorm (fun x => (c • F) (t,x)) 2 volume =
      ‖c‖ₑ * eLpNorm (fun x => F (t,x)) 2 volume := eLpNorm_const_smul c _ 2 volume
  unfold ordinaryNorm
  simp_rw [e]
  exact lintegral_const_mul' _ _ (by finiteness)

theorem dyadic_mul {ι : Type*} [MeasurableSpace ι] (τ : Measure ι) (c : ℝ) (F : ι × Space → ℝ) :
    sourceNorm τ (c • F) = ‖c‖ₑ * sourceNorm τ F := by
  simp only [sourceNorm,shellL2,eLpNorm_const_smul,← mul_left_comm ‖c‖ₑ,ENNReal.tsum_mul_left]

/-- Physical source convergence for each of the two source spaces separately.
The hypotheses only ask finiteness in the norm being used. -/
theorem spatialCut_source_convergence [MeasurableSpace ι] {τ : Measure ι} [SFinite τ]
    {U : Variables ι} (h : U.Sobolev τ) :
    (ordinaryNorm τ U.kinetic ≠ ∞ → Tendsto (fun n : ℕ => ordinaryNorm τ (cutError U ((n:ℝ)+1))) atTop (𝓝 0)) ∧
    (sourceNorm τ U.kinetic ≠ ∞ → Tendsto (fun n : ℕ => sourceNorm τ (cutError U ((n:ℝ)+1))) atTop (𝓝 0)) := by
  obtain ⟨K,hK,hb⟩ := cutError_bound
  let D := K • U.size
  have bound (n : ℕ) : ∀ᵐ z ∂τ.prod volume, ‖cutError U ((n:ℝ)+1) z‖ ≤ ‖D z‖ := by
    apply Eventually.of_forall
    intro z
    rw [show ‖D z‖ = K * U.size z by
      exact Real.norm_of_nonneg (mul_nonneg hK.le (Real.sqrt_nonneg _))]
    exact hb U _ (by positivity) z
  constructor
  · intro hO
    apply ordinary_vanish_dominated (fun n => cutError_meas h _) (h.size_meas.const_smul K) _ bound
      (Eventually.of_forall (cutError_eventually U))
    rw [ordinary_mul]
    exact ENNReal.mul_ne_top (by finiteness) ((h.ordinary_bound.trans_lt (ENNReal.mul_lt_top (by norm_num) hO.lt_top)).ne)
  · intro hS
    apply dyadic_vanish_outside (D := D) _ bound (fun n => Eventually.of_forall (fun z hz => cutError_inner (by positivity) U z hz))
    rw [show D = K • U.size from rfl,dyadic_mul]
    exact ENNReal.mul_ne_top (by finiteness) ((h.weighted_bound.trans_lt (ENNReal.mul_lt_top (by norm_num) hS.lt_top)).ne)

end Variables
end ChaplyginBlowup.Acoustic
