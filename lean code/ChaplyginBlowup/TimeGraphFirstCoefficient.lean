import ChaplyginBlowup.TimeGraphCoefficientTrace
import ChaplyginBlowup.ProductL2Slices
import ChaplyginBlowup.HilbertL2Dominated
import ChaplyginBlowup.L2OperatorFieldLimits
import ChaplyginBlowup.ExteriorCutoff
import ChaplyginBlowup.SymmetricPhysicalTesting
import ChaplyginBlowup.AcousticCommutatorPotentials

/-! The actual acoustic time graph needs a bound on the first time
derivative of the coefficient. Compact spatial localization and strong
graph convergence remove the auxiliary second-derivative bound. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

local notation "H" => HilbertSpatialL2 ℂ
local notation "dt" => ((1,0):SpaceTime)

private def acousticJointSlices (T : ℝ) :
    JointL2 ℂ (timeMeasure T) (volume : Measure Space) ≃ₗᵢ[ℝ] TimeL2 T H :=
  productL2Slices

private theorem acousticJointSlices_symm_ae {T : ℝ} (u : TimeL2 T H) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      u t x = (acousticJointSlices T).symm u (t,x) := by
  let e := acousticJointSlices T
  have h := productL2Slices_ae (e.symm u)
  change ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
    e (e.symm u) t x = e.symm u (t,x) at h
  simpa only [e.apply_symm_apply] using h

def acousticTimeMultiplier {T : ℝ} {A : SpaceTime → ℂ →L[ℝ] ℂ}
    (hA : MemLp A ⊤ ((timeMeasure T).prod (volume : Measure Space))) :
    TimeL2 T H →L[ℝ] TimeL2 T H :=
  let e := acousticJointSlices T
  let L := operatorFieldOnL2 _ (hA.toLp A)
  e.toLinearIsometry.toContinuousLinearMap.comp
    (L.comp e.symm.toLinearIsometry.toContinuousLinearMap)

set_option maxHeartbeats 5300000 in
theorem acousticTimeMultiplier_ae {T : ℝ} {A : SpaceTime → ℂ →L[ℝ] ℂ}
    (hA : MemLp A ⊤ ((timeMeasure T).prod (volume : Measure Space))) (u : TimeL2 T H) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      acousticTimeMultiplier hA u t x = A (t,x) (u t x) := by
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let e := acousticJointSlices T
  let f := e.symm u
  let g := operatorFieldOnL2 μ (hA.toLp A) f
  have hg : (g : SpaceTime → ℂ) =ᵐ[μ] fun z => A z (f z) := by
    filter_upwards [operatorFieldOnL2_ae μ (hA.toLp A) f,hA.coeFn_toLp] with z hz hAz
    exact hz.trans (congrArg (fun B : ℂ →L[ℝ] ℂ => B (f z)) hAz)
  have h₁ := productL2Slices_ae g
  have h₂ := Measure.ae_ae_eq_curry_of_prod hg
  filter_upwards [h₁,h₂,acousticJointSlices_symm_ae u] with t ht hgt hft
  filter_upwards [ht,hgt,hft] with x hx hgx hfx
  change e g t x = A (t,x) (u t x)
  exact (hx.trans hgx).trans (congrArg (A (t,x)) hfx.symm)

theorem tendsto_acousticTimeMultiplier {T : ℝ} {A : ℕ → SpaceTime → ℂ →L[ℝ] ℂ}
    {B : SpaceTime → ℂ →L[ℝ] ℂ}
    (hA : ∀ n, MemLp (A n) ⊤ ((timeMeasure T).prod (volume : Measure Space)))
    (hB : MemLp B ⊤ ((timeMeasure T).prod (volume : Measure Space))) {C : ℝ} (hC : 0 ≤ C)
    (hAb : ∀ n, ∀ᵐ z ∂(timeMeasure T).prod volume, ‖A n z‖ ≤ C)
    (hBb : ∀ᵐ z ∂(timeMeasure T).prod volume, ‖B z‖ ≤ C)
    (hLim : ∀ᵐ z ∂(timeMeasure T).prod volume, Tendsto (fun n => A n z) atTop (𝓝 (B z)))
    (u : TimeL2 T H) :
    Tendsto (fun n => acousticTimeMultiplier (hA n) u) atTop (𝓝 (acousticTimeMultiplier hB u)) := by
  let e := acousticJointSlices T
  have h := tendsto_boundedL2Multiplier_of_ae hA hB hC hAb hBb hLim (e.symm u)
  exact (e.continuous.tendsto (boundedL2Multiplier hB (e.symm u))).comp h

private def coefficientCutoff (n : ℕ) (x : Space) : ℝ := outerCutoff ((n:ℝ)+1) x

private theorem coefficientCutoff_range (n : ℕ) (x : Space) :
    coefficientCutoff n x ∈ Icc (0:ℝ) 1 := outerCutoff_range _ x

set_option maxHeartbeats 7100000 in
private theorem tendsto_acoustic_timeL2_of_cutoff {T : ℝ}
    (u : TimeL2 T H) (uₙ : ℕ → TimeL2 T H)
    (h : ∀ n, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      uₙ n t x = coefficientCutoff n x • u t x) : Tendsto uₙ atTop (𝓝 u) := by
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let e := acousticJointSlices T
  let f := e.symm u
  let D (n : ℕ) := e.symm (uₙ n)-f
  have hRep (n : ℕ) : (D n : SpaceTime → ℂ) =ᵐ[μ]
      fun z => (coefficientCutoff n z.2-1) • f z := by
    have hc : Continuous (fun z : SpaceTime => coefficientCutoff n z.2-1) :=
      (((outerCutoff_smooth ((n:ℝ)+1)).continuous.comp continuous_snd).sub continuous_const)
    have hm : AEStronglyMeasurable (fun z => (coefficientCutoff n z.2-1) • f z) μ :=
      hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
    apply ae_eq_of_timeSlices (Lp.aestronglyMeasurable (D n)) hm
    have hd := Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_sub (e.symm (uₙ n)) f)
    filter_upwards [h n,acousticJointSlices_symm_ae u,acousticJointSlices_symm_ae (uₙ n),hd]
      with t ht hu hv he
    filter_upwards [ht,hu,hv,he] with x hx hux hvx hex
    change D n (t,x) = e.symm (uₙ n) (t,x)-f (t,x) at hex
    rw [hex,← hvx,hx,hux,sub_smul,one_smul]
  have hB (n : ℕ) : ∀ᵐ z ∂μ, ‖D n z‖^2 ≤ ‖f z‖^2 := by
    filter_upwards [hRep n] with z hz
    have hi := coefficientCutoff_range n z.2
    have hc : |coefficientCutoff n z.2-1| ≤ 1 := abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
    rw [hz,norm_smul,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc) 2
  have hLim : ∀ᵐ z ∂μ, Tendsto (fun n => D n z) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [ae_all_iff.mpr hRep] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [outerCutoff_exhausts z.2] with n hn
    rw [hz n,show coefficientCutoff n z.2 = 1 from hn.1,sub_self,zero_smul]
  have hD := tendsto_hilbertL2_zero_of_dominated D (fun z => ‖f z‖^2)
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)) hB hLim
  have hNorm : Tendsto (fun n => ‖D n‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [norm_zero] using hD.norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [D,f,← map_sub,e.symm.norm_map] using hNorm

private theorem timePartial_cutoff_product {O : Set SpaceTime} (hO : IsOpen O)
    (n : ℕ) {A : SpaceTime → ℂ →L[ℝ] ℂ}
    (hA : ContDiffOn ℝ ∞ A O) :
    EqOn (directional dt (fun z => coefficientCutoff n z.2 • A z))
      (fun z => coefficientCutoff n z.2 • directional dt A z) O := by
  have hχ : ContDiff ℝ ∞ (fun z : SpaceTime => coefficientCutoff n z.2) :=
    (outerCutoff_smooth ((n:ℝ)+1)).comp contDiff_snd
  have hg : ContDiffOn ℝ ∞ (fun z => coefficientCutoff n z.2 • A z) O :=
    hχ.contDiffOn.smul hA
  intro z hz
  have hD := hasDerivAt_timeSlice (z := z)
    ((hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
  have hF := hasDerivAt_timeSlice (z := z)
    ((hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
  exact hF.unique (hD.const_smul (coefficientCutoff n z.2))

set_option maxHeartbeats 6200000 in
private theorem exists_cutoff_timeCoefficient_graph {T C D : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {O : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {A : SpaceTime → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A O)
    (hAb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖A z‖ ≤ C)
    (hDb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional dt A z‖ ≤ D)
    (n : ℕ) (u : H1 (E := H) T) :
    ∃ w : H1 (E := H) T,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (w : Graph T H).fst t x = coefficientCutoff n x • (A (t,x) ((u : Graph T H).fst t x))) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (w : Graph T H).snd t x = coefficientCutoff n x •
          (directional dt A (t,x) ((u : Graph T H).fst t x)+A (t,x) ((u : Graph T H).snd t x)) := by
  let B (z : SpaceTime) := coefficientCutoff n z.2 • A z
  let J := Icc 0 T ×ˢ (univ : Set Space)
  have hχ : ContDiff ℝ ∞ (fun z : SpaceTime => coefficientCutoff n z.2) :=
    (outerCutoff_smooth ((n:ℝ)+1)).comp contDiff_snd
  have hB : ContDiffOn ℝ ∞ B O := hχ.contDiffOn.smul hA
  have h₁ : EqOn (directional dt B) (fun z => coefficientCutoff n z.2 • directional dt A z) O :=
    timePartial_cutoff_product hO n hA
  have hAd := directional_contDiffOn hO dt hA
  have h₂ : EqOn (directional dt (directional dt B))
      (fun z => coefficientCutoff n z.2 • directional dt (directional dt A) z) O :=
    (directional_congr hO dt h₁).trans (timePartial_cutoff_product hO n hAd)
  have hSize (z : SpaceTime) (P : ℂ →L[ℝ] ℂ) :
      ‖coefficientCutoff n z.2 • P‖ ≤ ‖P‖ := by
    have hb := coefficientCutoff_range n z.2
    rw [norm_smul,Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  let R : ℝ := (n:ℝ)+1
  let S : Set SpaceTime := Icc 0 T ×ˢ Metric.closedBall 0 (2*R)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hSub : S ⊆ O := fun _ hz => hSlab ⟨hz.1,mem_univ _⟩
  have hReg := (directional_contDiffOn hO dt hAd).continuousOn.mono hSub
  have hBound := hS.exists_bound_of_continuousOn hReg
  rcases hBound with ⟨K,hK⟩
  have hB₀ (z : SpaceTime) (hz : z ∈ J) : ‖B z‖ ≤ C := (hSize z (A z)).trans (hAb z hz)
  have hB₁ (z : SpaceTime) (hz : z ∈ J) : ‖directional dt B z‖ ≤ D := by
    rw [h₁ (hSlab hz)]
    exact (hSize z _).trans (hDb z hz)
  have hB₂ (z : SpaceTime) (hz : z ∈ J) : ‖directional dt (directional dt B) z‖ ≤ max 0 K := by
    rw [h₂ (hSlab hz)]
    by_cases hx : z.2 ∈ Metric.closedBall (0:Space) (2*R)
    · exact (hSize z _).trans ((hK z ⟨hz.1,hx⟩).trans (le_max_right _ _))
    · have ha : 2*R ≤ ‖z.2‖ := by
        rw [Metric.mem_closedBall,dist_zero_right] at hx
        exact (lt_of_not_ge hx).le
      have hR : 0 < R := by dsimp only [R]; positivity
      change ‖coefficientCutoff n z.2 • directional dt (directional dt A) z‖ ≤ max 0 K
      rw [show coefficientCutoff n z.2 = 0 from outerCutoff_outer hR ha,norm_smul,norm_zero,zero_mul]
      exact le_max_left _ _
  have hGraph := exists_timeSpatialCoefficient_graph hT hC hD (le_max_left 0 K) hO hSlab
    B hB hB₀ hB₁ hB₂ u
  rcases hGraph with ⟨w,hw,hwd,_⟩
  have htime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      (fun _ ht => Ioc_subset_Icc_self ht)
  refine ⟨w,hw,?_⟩
  filter_upwards [hwd,htime] with t ht htc
  filter_upwards [ht] with x hx
  rw [hx,h₁ (hSlab ⟨htc,mem_univ x⟩)]
  simp only [B,smul_apply,smul_add]


set_option maxHeartbeats 6900000 in
private theorem timeSpatialCoefficient_trace_of_firstBound {T C D : ℝ} (hT : 0 < T)
    (hD : 0 ≤ D) {O : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {A : SpaceTime → ℂ →L[ℝ] ℂ} (hA : ContDiffOn ℝ ∞ A O)
    (hAb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖A z‖ ≤ C)
    (hDb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional dt A z‖ ≤ D)
    (u w : H1 (E := H) T)
    (hw : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (w : Graph T H).fst t x = A (t,x) ((u : Graph T H).fst t x)) :
    ∀ t : Icc 0 T, (trace hT w t : Space → ℂ) =ᵐ[volume] fun x => A (t,x) (trace hT u t x) := by
  let a (t : ℝ) (x : Space) := if t ∈ Icc 0 T then A (t,x) else 0
  have hSlices (t : ℝ) : MemLp (a t) ⊤ (volume : Measure Space) := by
    by_cases ht : t ∈ Icc 0 T
    · have hAc : Continuous (fun x : Space => A (t,x)) :=
        continuousOn_univ.mp (hA.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x _ => hSlab ⟨ht,mem_univ x⟩))
      simpa only [a,if_pos ht] using memLp_top_of_bound hAc.aestronglyMeasurable C
        (Eventually.of_forall fun x => hAb (t,x) ⟨ht,mem_univ x⟩)
    · simpa only [a,if_neg ht] using memLp_top_const (μ := (volume : Measure Space)) (0:ℂ →L[ℝ] ℂ)
  let P := spatialCoefficient a hSlices
  have hP : ContinuousOn P (Icc 0 T) := by
    refine (spatialCoefficient_lipschitzOnWith a hSlices (L := ⟨D,hD⟩) ?_).continuousOn
    intro s hs t ht
    filter_upwards with x
    have hDer (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivAt (fun y => A (y,x)) (directional dt A (r,x)) r :=
      hasDerivAt_timeSlice (z := (r,x))
        ((hA.contDiffAt (hO.mem_nhds (hSlab ⟨hr,mem_univ x⟩))).differentiableAt (by simp))
    simp only [a,if_pos hs,if_pos ht,dist_eq_norm]
    exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hDer r hr).hasDerivWithinAt) (fun r hr => hDb _ ⟨hr,mem_univ x⟩) ht hs
  have hRep (t : ℝ) (ht : t ∈ Icc 0 T) (U : H) :
      (P t U : Space → ℂ) =ᵐ[volume] fun x => A (t,x) (U x) := by
    filter_upwards [operatorFieldOnL2_ae volume ((hSlices t).toLp (a t)) U,
      (hSlices t).coeFn_toLp] with x hx ha
    rw [show (P t U) x = ((hSlices t).toLp (a t) x) (U x) from hx,ha]
    simp only [a,if_pos ht]
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      (fun _ h => Ioc_subset_Icc_self h)
  have hW : ∀ᵐ t ∂timeMeasure T, (w : Graph T H).fst t = P t ((u : Graph T H).fst t) := by
    filter_upwards [hTime,hw] with t ht hActual
    apply Lp.ext
    exact EventuallyEq.trans hActual (hRep t ht ((u : Graph T H).fst t)).symm
  intro t
  rw [trace_eq_timeOperator_apply hT P hP u w hW t]
  exact hRep t t.2 (trace hT u t)

set_option maxHeartbeats 15500000 in
theorem exists_timeSpatialCoefficient_graph_of_firstBound {T C D : ℝ} (hT : 0 < T)
    (hD : 0 ≤ D) {O : Set SpaceTime} (hO : IsOpen O)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (A : SpaceTime → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A O)
    (hAb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖A z‖ ≤ C)
    (hDb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional dt A z‖ ≤ D)
    (u : H1 (E := H) T) :
    ∃ w : H1 (E := H) T,
      (∀ᵐ t ∂timeMeasure T, (fun x => (w : Graph T H).fst t x) =ᵐ[volume]
        fun x => A (t,x) ((u : Graph T H).fst t x)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => (w : Graph T H).snd t x) =ᵐ[volume]
        fun x => directional dt A (t,x) ((u : Graph T H).fst t x)+A (t,x) ((u : Graph T H).snd t x)) ∧
      ∀ t : Icc 0 T, (trace hT w t : Space → ℂ) =ᵐ[volume] fun x => A (t,x) (trace hT u t x) := by
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  let J := Icc 0 T ×ˢ (univ : Set Space)
  let B := directional dt A
  have hTime : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      (fun _ h => Ioc_subset_Icc_self h)
  have hJ : ∀ᵐ z ∂μ, z ∈ J := ae_on_time_cylinder measurableSet_Icc hTime
  have hMem {C' : ℝ} {F : SpaceTime → ℂ →L[ℝ] ℂ} (hF : ContDiffOn ℝ ∞ F O)
      (hFB : ∀ z ∈ J, ‖F z‖ ≤ C') : MemLp F ⊤ μ :=
    memLp_top_of_bound (continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Icc hTime
      (hF.continuousOn.mono hSlab)) C' (hJ.mono fun z hz => hFB z hz)
  have hM := hMem hA hAb
  have hN := hMem (directional_contDiffOn hO dt hA) hDb
  let U : Graph T H := u
  let M := acousticTimeMultiplier hM
  let N := acousticTimeMultiplier hN
  let f := M U.fst
  let g := N U.fst+M U.snd
  have hF : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), f t x = A (t,x) (U.fst t x) :=
    acousticTimeMultiplier_ae hM U.fst
  have hG : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      g t x = B (t,x) (U.fst t x)+A (t,x) (U.snd t x) := by
    filter_upwards [Lp.coeFn_add (N U.fst) (M U.snd),acousticTimeMultiplier_ae hN U.fst,
      acousticTimeMultiplier_ae hM U.snd] with t ht hb ha
    change g t = N U.fst t+M U.snd t at ht
    rw [ht]
    filter_upwards [Lp.coeFn_add (N U.fst t) (M U.snd t),hb,ha] with x hx hb' ha'
    exact hx.trans (congrArg₂ (·+·) hb' ha')
  have hC : 0 ≤ C := (norm_nonneg (A (0,0))).trans (hAb (0,0) ⟨⟨le_rfl,hT.le⟩,mem_univ _⟩)
  have hLocal (n : ℕ) := exists_cutoff_timeCoefficient_graph hT hC hD hO hSlab hA hAb hDb n u
  choose W hW hWd using hLocal
  let Wₙ (n : ℕ) : Graph T H := W n
  have hLimVal : Tendsto (fun n => (Wₙ n).fst) atTop (𝓝 f) := by
    apply tendsto_acoustic_timeL2_of_cutoff
    intro n
    filter_upwards [hW n,hF] with t hcut ht
    filter_upwards [hcut,ht] with x hx hv
    exact hx.trans (congrArg (coefficientCutoff n x • ·) hv.symm)
  have hLimDer : Tendsto (fun n => (Wₙ n).snd) atTop (𝓝 g) := by
    apply tendsto_acoustic_timeL2_of_cutoff
    intro n
    filter_upwards [hWd n,hG] with t hcut ht
    filter_upwards [hcut,ht] with x hx hv
    exact hx.trans (congrArg (coefficientCutoff n x • ·) hv.symm)
  let Z : Graph T H := WithLp.toLp 2 (f,g)
  have hLim : Tendsto Wₙ atTop (𝓝 Z) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto (f,g)).comp (hLimVal.prodMk_nhds hLimDer)
  have hClosed : IsClosed (H1 (E := H) T : Set (Graph T H)) :=
    (smoothGraph (E := H) T).range.isClosed_topologicalClosure
  let w : H1 (E := H) T := ⟨Z,hClosed.mem_of_tendsto hLim (Eventually.of_forall fun n => (W n).property)⟩
  exact ⟨w,hF,hG,timeSpatialCoefficient_trace_of_firstBound hT hD hO hSlab hA hAb hDb u w hF⟩

end ChaplyginBlowup.TimeSobolev
