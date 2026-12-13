import ChaplyginBlowup.AcousticDensityEnvelope
import Mathlib.Topology.MetricSpace.Thickening

/-! Keep the physical density bound while extending the time representative
outside the slab. Radial smallness is only used on the original slab. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff ENNReal BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Helmholtz

private theorem density_bound_of_uniform_sound_change {c C : Space → ℝ} {m η q : ℝ}
    (hm : 0 < m-η) (hc : ∀ x, m ≤ c x)
    (hC : ∀ x, |C x-c x| ≤ η) (hOsc : ∀ x, |c 0-c x| ≤ q) (hη : 0 ≤ η) (hq : 0 ≤ q) :
    (∀ x, m-η ≤ C x) ∧
    ∀ x, |relativeDensity (fun y => (C y)⁻¹) x| ≤ (q+2*η)/(m-η) := by
  have hlo (x : Space) : m-η ≤ C x := by
    linarith only [hc x, (abs_le.mp (hC x)).1]
  refine ⟨hlo,fun x => ?_⟩
  have hx := hm.trans_le (hlo x)
  have hEq : relativeDensity (fun y => (C y)⁻¹) x = (C 0-C x)/C x := by
    change (C x)⁻¹/(C 0)⁻¹-1 = _
    rw [div_inv_eq_mul,sub_div,div_self hx.ne',div_eq_mul_inv,mul_comm]
  rw [hEq,abs_div,abs_of_pos hx]
  have hTriangle : |C 0-C x| ≤ q+2*η := by
    have h₁ := abs_add_le (C 0-c 0) (c 0-C x)
    have h₂ := abs_add_le (c 0-c x) (c x-C x)
    rw [sub_add_sub_cancel] at h₁ h₂
    rw [abs_sub_comm (c x) (C x)] at h₂
    linarith only [h₁,h₂,hC 0,hC x,hOsc x]
  exact (div_le_div_of_nonneg_right hTriangle hx.le).trans
    (div_le_div_of_nonneg_left (by linarith) hm (hlo x))

/-- The small density bound extends to a larger open time interval under
uniform time continuity of the very same sound representative. -/
theorem exists_open_time_neighborhood_with_density_bound {T m : ℝ} (hm : 0 < m)
    (c : ℝ → Space →ᵇ ℝ) (hc : Continuous c)
    (hMin : ∀ t ∈ Icc (0:ℝ) T, ∀ x, m ≤ c t x)
    (hOsc : ∀ t ∈ Icc (0:ℝ) T, ∀ x,
      |c t 0-c t x| ≤ (annularDensityThreshold*m)/4) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ thickening η (Icc (0:ℝ) T),
      (∀ x, m/2 ≤ c t x) ∧
      ∀ x, |relativeDensity (fun y => (c t y)⁻¹) x| ≤ annularDensityThreshold := by
  let q := annularDensityThreshold*m/4
  let r := annularDensityThreshold*m/8
  have hr : 0 < r := div_pos (mul_pos annularDensityThreshold_pos hm) (by norm_num)
  let U := ⋃ t ∈ Icc (0:ℝ) T, c ⁻¹' ball (c t) r
  have hU : IsOpen U := isOpen_iUnion fun t => isOpen_iUnion fun _ => isOpen_ball.preimage hc
  have hIU : Icc (0:ℝ) T ⊆ U := fun t ht =>
    mem_iUnion₂.mpr ⟨t,ht,mem_ball_self hr⟩
  obtain ⟨η,hη,hSub⟩ := isCompact_Icc.exists_thickening_subset_open hU hIU
  refine ⟨η,hη,fun s hs => ?_⟩
  obtain ⟨t,ht,hst⟩ := mem_iUnion₂.mp (hSub hs)
  have hrm : r ≤ m/2 := by
    have h := mul_le_mul_of_nonneg_right annularDensityThreshold_le_half hm.le
    dsimp only [r]
    linarith
  have hm' : 0 < m-r := by linarith
  have hChange (x : Space) : |c s x-c t x| ≤ r := by
    change dist (c s) (c t) < r at hst
    rw [dist_eq_norm] at hst
    simpa only [BoundedContinuousFunction.sub_apply,Real.norm_eq_abs] using
      ((c s-c t).norm_coe_le_norm x).trans hst.le
  obtain ⟨hLo,hRel⟩ := density_bound_of_uniform_sound_change hm' (hMin t ht) hChange (hOsc t ht) hr.le
    (div_nonneg (mul_nonneg annularDensityThreshold_pos.le hm.le) (by norm_num))
  refine ⟨fun x => (by linarith : m/2 ≤ m-r).trans (hLo x),fun x => (hRel x).trans ?_⟩
  apply (div_le_iff₀ hm').mpr
  calc
    q+2*r = annularDensityThreshold*(m/2) := by dsimp only [q,r]; ring
    _ ≤ annularDensityThreshold*(m-r) := mul_le_mul_of_nonneg_left (by linarith) annularDensityThreshold_pos.le

/-- Keep the joint two derivatives on a neighborhood of the original slab,
and use constant-time end slices outside it. The global positive lower
bound and density contrast are obtained from radial data on the slab. -/
theorem exists_global_sound_extension_with_density_bound {T m : ℝ}
    (hT : 0 ≤ T) (hm : 0 < m) (c : ℝ → Space →ᵇ ℝ) (hc : Continuous c)
    (hJoint : ContDiff ℝ 2 (fun z : (ℝ × Space) => c z.1 z.2))
    (hSmooth : ∀ t, ContDiff ℝ ∞ (c t : Space → ℝ))
    (hMin : ∀ t ∈ Icc (0:ℝ) T, ∀ x, m ≤ c t x)
    {B : ℝ → ℝ} (hB : Measurable B) (hB₀ : ∀ r, 0 ≤ B r)
    (hRad : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖fderiv ℝ (c t : Space → ℝ) x‖ ≤ B ‖x‖)
    (hSmall : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤ ENNReal.ofReal (annularDensityThreshold*m/4)) :
    ∃ (η : ℝ) (C : (ℝ × Space) → ℝ), 0 < η ∧ Continuous C ∧
      EqOn C (fun z => c z.1 z.2) (Icc (-η) (T+η) ×ˢ (univ : Set Space)) ∧
      ContDiffOn ℝ 2 C (Ioo (-η) (T+η) ×ˢ (univ : Set Space)) ∧
      (∀ t, ContDiff ℝ ∞ (fun x => C (t,x))) ∧
      (∀ z, m/2 ≤ C z) ∧
      (∀ t x, |relativeDensity (fun y => (C (t,y))⁻¹) x| ≤ annularDensityThreshold) := by
  have hInt : IntegrableOn B (Ioi (0:ℝ)) := memLp_one_iff_integrable.mp
    ⟨hB.aestronglyMeasurable,hSmall.trans_lt ENNReal.ofReal_lt_top⟩
  have hIntNorm : (∫ s in Ioi (0:ℝ), B s) = (eLpNorm B 1 (volume.restrict (Ioi (0:ℝ)))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hB₀) hInt.1,eLpNorm_one_eq_lintegral_enorm]
    exact congrArg ENNReal.toReal (lintegral_congr fun s => (Real.enorm_of_nonneg (hB₀ s)).symm)
  have hIntSmall : (∫ s in Ioi (0:ℝ), B s) ≤ annularDensityThreshold*m/4 := by
    rw [hIntNorm,← ENNReal.toReal_ofReal (div_nonneg (mul_nonneg annularDensityThreshold_pos.le hm.le) (by norm_num))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hSmall
  have hOsc (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x : Space) :
      |c t 0-c t x| ≤ annularDensityThreshold*m/4 := by
    rw [abs_sub_comm]
    exact (sound_oscillation_le_radial_integral ((hSmooth t).of_le (by simp)) hInt hB₀ (hRad t ht) x).trans hIntSmall
  obtain ⟨δ,hδ,hNeighborhood⟩ := exists_open_time_neighborhood_with_density_bound hm c hc hMin hOsc
  let η := δ/2
  have hη : 0 < η := half_pos hδ
  have hηδ : η < δ := half_lt_self hδ
  have hSize : -η ≤ T+η := by linarith
  have hWide : Icc (-η) (T+η) ⊆ thickening δ (Icc (0:ℝ) T) := by
    intro t ht
    refine mem_thickening_iff.mpr ?_
    rcases lt_trichotomy t 0 with h | rfl | h
    · refine ⟨0,⟨le_rfl,hT⟩,?_⟩
      rw [Real.dist_eq,sub_zero,abs_of_neg h]
      linarith only [ht.1,hηδ]
    · exact ⟨0,⟨le_rfl,hT⟩,by simpa only [dist_self] using hδ⟩
    by_cases htT : t ≤ T
    · exact ⟨t,⟨h.le,htT⟩,by simpa only [dist_self] using hδ⟩
    · refine ⟨T,⟨hT,le_rfl⟩,?_⟩
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge htT))]
      linarith only [ht.2,hηδ]
  let C (z : (ℝ × Space)) := c (projIcc (-η) (T+η) hSize z.1) z.2
  have hC : Continuous C := continuous_eval.comp
    (((hc.comp continuous_subtype_val).comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  have hEq : EqOn C (fun z : (ℝ × Space) => c z.1 z.2) (Icc (-η) (T+η) ×ˢ (univ : Set Space)) :=
    fun z hz => by rw [show C z = c (projIcc (-η) (T+η) hSize z.1) z.2 from rfl,projIcc_of_mem hSize hz.1]
  refine ⟨η,C,hη,hC,hEq,hJoint.contDiffOn.congr ?_,?_,?_,?_⟩
  · exact fun z hz => hEq ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  · intro t
    exact hSmooth (projIcc (-η) (T+η) hSize t)
  · intro z
    exact (hNeighborhood _ (hWide (projIcc (-η) (T+η) hSize z.1).property)).1 z.2
  · intro t x
    exact (hNeighborhood _ (hWide (projIcc (-η) (T+η) hSize t).property)).2 x

end ChaplyginBlowup.Helmholtz
