import ChaplyginBlowup.OuterTimeFaceReflection
import ChaplyginBlowup.ClosedSlabDensityNeighborhood
import ChaplyginBlowup.SpatialCoefficientTraceContinuity

/-! Uniform spatial estimates for the three physical samples used by the
second-order time reflection. The density collar uses only continuity of
the original zero-order time trace in the uniform spatial norm. -/

noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff NNReal BoundedContinuousFunction ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_three_samples_le {a b d : E} {M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖(3:ℝ) • a - (3:ℝ) • b + d‖ ≤ 7*M := by
  calc
    _ ≤ ‖(3:ℝ) • a - (3:ℝ) • b‖ + ‖d‖ := norm_add_le _ _
    _ ≤ ‖(3:ℝ) • a‖ + ‖(3:ℝ) • b‖ + ‖d‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ 7*M := by rw [norm_smul,norm_smul]; norm_num; linarith

/-- Closed-slab value and spatial derivative bounds control the same
quantities at every extended time, uniformly in the spatial variable. -/
theorem closedTimeReflection_spatial_caps {T : ℝ} (hT : 0 < T) {f : SpaceTime → E} {M K : ℝ}
    (diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun x : Space => f (t,x)))
    (caps : ∀ t ∈ Icc 0 T, ∀ x : Space,
      ‖f (t,x)‖ ≤ M ∧ ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ K) (t : ℝ) (x : Space) :
    ‖closedTimeReflection hT f (t,x)‖ ≤ 7*M ∧
      ‖fderiv ℝ (fun y => closedTimeReflection hT f (t,y)) x‖ ≤ 7*K := by
  let s := reflectionTime hT t
  let a : ℝ := projIcc 0 T hT.le s
  let b := 2*a-s
  let d := 3*a-2*s
  have ha : a ∈ Icc 0 T := (projIcc 0 T hT.le s).property
  obtain ⟨hb,hd⟩ := (reflection_nodes_mem hT t).2
  have rate (r : ℝ) (hr : r ∈ Icc 0 T) := (diff r hr x).hasFDerivAt
  have der := (((rate a ha).const_smul (3:ℝ)).sub ((rate b hb).const_smul (3:ℝ))).add (rate d hd)
  refine ⟨norm_three_samples_le (caps a ha x).1 (caps b hb x).1 (caps d hd x).1,?_⟩
  rw [show fderiv ℝ (fun y => closedTimeReflection hT f (t,y)) x =
      (3:ℝ) • fderiv ℝ (fun y => f (a,y)) x - (3:ℝ) • fderiv ℝ (fun y => f (b,y)) x +
      fderiv ℝ (fun y => f (d,y)) x from der.fderiv]
  exact norm_three_samples_le (caps a ha x).2 (caps b hb x).2 (caps d hd x).2

/-- Continuity of the finite zero-order trace in the spatial sup norm
passes through time reflection on the entire real line. -/
theorem exists_boundedContinuous_closedTimeReflection {T : ℝ} (hT : 0 < T) {f : SpaceTime → E}
    (trace : HasContinuousBoundedSpatialDerivativesTo 0 (fun t : Icc (0:ℝ) T => fun x => f (t,x))) :
    ∃ G : ℝ → Space →ᵇ E, Continuous G ∧ ∀ t x, G t x = closedTimeReflection hT f (t,x) := by
  obtain ⟨F,cF,rep⟩ := trace [] le_rfl
  let s := reflectionTime hT
  let a (t : ℝ) := projIcc 0 T hT.le (s t)
  let b (t : ℝ) : Icc (0:ℝ) T := ⟨2*(a t:ℝ)-s t,((reflection_nodes_mem hT t).2).1⟩
  let d (t : ℝ) : Icc (0:ℝ) T := ⟨3*(a t:ℝ)-2*s t,((reflection_nodes_mem hT t).2).2⟩
  have cs : Continuous s := continuous_subtype_val.comp continuous_projIcc
  have ca : Continuous a := continuous_projIcc.comp cs
  have ca' := continuous_subtype_val.comp ca
  have cb : Continuous b := ((continuous_const.mul ca').sub cs).subtype_mk _
  have cd : Continuous d := ((continuous_const.mul ca').sub (continuous_const.mul cs)).subtype_mk _
  let G (t : ℝ) := (3:ℝ) • F (a t) - (3:ℝ) • F (b t) + F (d t)
  refine ⟨G,(((cF.comp ca).const_smul (3:ℝ)).sub ((cF.comp cb).const_smul (3:ℝ))).add (cF.comp cd),?_⟩
  intro t x
  change (3:ℝ) • F (a t) x - (3:ℝ) • F (b t) x + F (d t) x = _
  rw [rep,rep,rep]
  rfl

private theorem exists_closed_time_collar {T : ℝ} (hT : 0 < T) {U : Set ℝ}
    (oU : IsOpen U) (inc : Icc 0 T ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ η ≤ T/4 ∧ Icc (-η) (T+η) ⊆ U := by
  let a (t : ℝ) : ℝ := projIcc 0 T hT.le t
  obtain ⟨δ,hδ,near⟩ := isCompact_Icc.exists_thickening_subset_open oU inc
  let η := min (T/4) (δ/2)
  have pos : 0 < η := lt_min (by positivity) (half_pos hδ)
  refine ⟨η,pos,min_le_left _ _,?_⟩
  intro t ht
  have hη : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have distA : dist t (a t) < δ := by
    rw [Real.dist_eq]
    rcases le_total t 0 with left | left
    · have e : a t = 0 := congrArg Subtype.val (projIcc_of_le_left hT.le left)
      rw [e,sub_zero,abs_of_nonpos left]
      linarith [ht.1]
    rcases le_total t T with right | right
    · have e : a t = t := congrArg Subtype.val (projIcc_of_mem hT.le ⟨left,right⟩)
      simpa only [e,sub_self,abs_zero] using hδ
    · have e : a t = T := congrArg Subtype.val (projIcc_of_right_le hT.le right)
      rw [e,abs_of_nonneg (sub_nonneg.mpr right)]
      linarith [ht.2]
  exact near (mem_thickening_iff.mpr ⟨a t,(projIcc 0 T hT.le t).property,distA⟩)

/-- Uniformly in space the reflected value approaches the original
endpoint trace, to any prescribed tolerance on a sufficiently thin collar. -/
theorem exists_closedTimeReflection_value_collar {T : ℝ} (hT : 0 < T) {f : SpaceTime → E}
    (trace : HasContinuousBoundedSpatialDerivativesTo 0 (fun t : Icc (0:ℝ) T => fun x => f (t,x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ T/4 ∧ ∀ t ∈ Icc (-η) (T+η), ∀ x,
      ‖closedTimeReflection hT f (t,x) - f (projIcc 0 T hT.le t,x)‖ ≤ ε := by
  obtain ⟨G,cG,rep⟩ := exists_boundedContinuous_closedTimeReflection hT trace
  let a (t : ℝ) : ℝ := projIcc 0 T hT.le t
  have ca : Continuous a := continuous_subtype_val.comp continuous_projIcc
  let U := {t : ℝ | ‖G t - G (a t)‖ < ε}
  have oU : IsOpen U := isOpen_lt (cG.sub (cG.comp ca)).norm continuous_const
  have inc : Icc 0 T ⊆ U := by
    intro t ht
    change ‖G t - G (projIcc 0 T hT.le t)‖ < ε
    simpa only [projIcc_of_mem hT.le ht,sub_self,norm_zero] using hε
  obtain ⟨η,hη,leT,near⟩ := exists_closed_time_collar hT oU inc
  refine ⟨η,hη,leT,?_⟩
  intro t ht x
  have ha : a t ∈ Icc 0 T := (projIcc 0 T hT.le t).property
  have small : ‖G t-G (a t)‖ ≤ ε := (near ht : t ∈ U).le
  have eq := (closedTimeReflection_eqOn hT f) (show (a t,x) ∈ Icc 0 T ×ˢ univ from ⟨ha,mem_univ x⟩)
  rw [← eq,← rep,← rep]
  exact ((G t-G (a t)).norm_coe_le_norm x).trans small

/-- The physical radial gradient estimate on the open time interval gives
a pointwise positive sound speed and the annular density bound on a single
larger closed time interval, uniformly on all of space. -/
theorem exists_closedTimeReflection_density_collar_of_radial {T m : ℝ} (hT : 0 < T) (hm : 0 < m)
    {c : SpaceTime → ℝ}
    (trace : HasContinuousBoundedSpatialDerivativesTo 0 (fun t : Icc (0:ℝ) T => fun x => c (t,x)))
    (slice : ∀ t ∈ Ioo 0 T, ContDiff ℝ 1 (fun x : Space => c (t,x)))
    (lower : ∀ t ∈ Icc 0 T, ∀ x, m ≤ c (t,x))
    {B : ℝ → ℝ} (hB : Measurable B) (posB : ∀ r > 0, 0 ≤ B r)
    (rad : ∀ t ∈ Ioo 0 T, ∀ x : Space, 0 < ‖x‖ → ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖)
    (small : eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤ ENNReal.ofReal (annularDensityThreshold*m/4)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ T/4 ∧ ∀ t ∈ Icc (-η) (T+η),
      (∀ x, m/2 ≤ closedTimeReflection hT c (t,x)) ∧
      ∀ x, |relativeDensity (fun y => (closedTimeReflection hT c (t,y))⁻¹) x| ≤ annularDensityThreshold := by
  obtain ⟨G,cG,rep⟩ := exists_boundedContinuous_closedTimeReflection hT trace
  have same (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : G t x = c (t,x) :=
    (rep t x).trans (closedTimeReflection_eqOn hT c ⟨ht,mem_univ x⟩)
  let μ := volume.restrict (Ioi (0:ℝ))
  have posAE : 0 ≤ᵐ[μ] B := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => posB r hr)
  have integ : Integrable B μ := memLp_one_iff_integrable.mp
    ⟨hB.aestronglyMeasurable,small.trans_lt ENNReal.ofReal_lt_top⟩
  have mass : (∫ r, B r ∂μ) ≤ annularDensityThreshold*m/4 := by
    have id : (∫ r, B r ∂μ) = (eLpNorm B 1 μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae posAE integ.1,eLpNorm_one_eq_lintegral_enorm]
      exact congrArg ENNReal.toReal (lintegral_congr_ae (posAE.mono
        (fun r hr => (Real.enorm_of_nonneg (hr : 0 ≤ B r)).symm)))
    rw [id,← ENNReal.toReal_ofReal (show 0 ≤ annularDensityThreshold*m/4 by
      positivity [annularDensityThreshold_pos])]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top small
  have osc (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      |G t 0-G t x| ≤ annularDensityThreshold*m/4 := by
    let B' (r : ℝ) := if 0 < r then B r else ‖fderiv ℝ (fun y => c (t,y)) 0‖
    have ae : B' =ᵐ[μ] B := (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => if_pos hr)
    have pos (r : ℝ) : 0 ≤ B' r := by
      by_cases h : 0 < r
      · simpa only [B',if_pos h] using posB r h
      · simp only [B',if_neg h,norm_nonneg]
    have deriv (y : Space) : ‖fderiv ℝ (fun z => c (t,z)) y‖ ≤ B' ‖y‖ := by
      by_cases hy : y = 0
      · simp [hy,B']
      · have h := norm_pos_iff.mpr hy
        simpa only [B',if_pos h] using rad t ht y h
    rw [same t (Ioo_subset_Icc_self ht),same t (Ioo_subset_Icc_self ht),abs_sub_comm]
    exact (sound_oscillation_le_radial_integral (slice t ht) (integ.congr ae.symm) pos deriv x).trans
      ((integral_congr_ae ae).le.trans mass)
  have oscClosed (x : Space) : Icc 0 T ⊆ {t : ℝ | |G t 0-G t x| ≤ annularDensityThreshold*m/4} := by
    have ev (y : Space) : Continuous (fun t => G t y) :=
      continuous_eval.comp (cG.prodMk continuous_const)
    rw [← closure_Ioo hT.ne]
    exact closure_minimal (fun t ht => osc t ht x) (isClosed_le ((ev 0).sub (ev x)).abs continuous_const)
  obtain ⟨δ,hδ,near⟩ := exists_open_time_neighborhood_with_density_bound hm G cG
    (fun t ht x => (same t ht x).symm ▸ lower t ht x) (fun t ht x => oscClosed x ht)
  obtain ⟨η,hη,leT,inside⟩ := exists_closed_time_collar hT isOpen_thickening (self_subset_thickening hδ _)
  refine ⟨η,hη,leT,fun t ht => ?_⟩
  simpa only [← rep] using near t (inside ht)

end ChaplyginBlowup.Acoustic
