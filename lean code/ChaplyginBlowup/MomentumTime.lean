import ChaplyginBlowup.MorawetzCurrent
import ChaplyginBlowup.RadialWeight
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the radial momentum integral in time, including the interchange of mixed time and space derivatives. -/
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
namespace ChaplyginBlowup.Acoustic

abbrev SpaceTime := ℝ × Space

def timePartial (u : SpaceTime → ℝ) (z : SpaceTime) : ℝ := fderiv ℝ u z (1,0)

def spaceDilation (u : SpaceTime → ℝ) (z : SpaceTime) : ℝ := fderiv ℝ u z (0,z.2) + u z

theorem spaceDilation_slice {u : SpaceTime → ℝ} {t : ℝ} {x : Space}
    (hu : DifferentiableAt ℝ u (t,x)) : spaceDilation u (t,x) = dilation (fun y => u (t,y)) x := by
  rw [spaceDilation,dilation,real_inner_comm,inner_gradient_left]
  have h : HasFDerivAt (fun y => u (t,y))
      ((fderiv ℝ u (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    hu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right _ _)
  rw [h.fderiv]
  rfl

theorem slice_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : SpaceTime → V} {t : ℝ} {x : Space} (hu : DifferentiableAt ℝ u (t,x)) :
    HasDerivAt (fun s => u (s,x)) (fderiv ℝ u (t,x) (1,0)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem smooth_timePartial {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (timePartial u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_spaceDilation {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (spaceDilation u) :=
  ((hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.prodMk contDiff_snd)).add hu

theorem spaceDilation_time_derivative {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => spaceDilation u (s,x)) (spaceDilation (timePartial u) (t,x)) t := by
  let D := fderiv ℝ u
  have hD : DifferentiableAt ℝ D (t,x) := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  have hder : HasDerivAt (fun s => spaceDilation u (s,x))
      ((fderiv ℝ D (t,x) (1,0)) (0,x) + timePartial u (t,x)) t := by
    let Z (w : SpaceTime) := D w (0,x) + u w
    let E := ContinuousLinearMap.apply ℝ ℝ ((0,x) : SpaceTime)
    have hZ : HasFDerivAt Z (E.comp (fderiv ℝ D (t,x)) + fderiv ℝ u (t,x)) (t,x) :=
      (E.hasFDerivAt.comp (t,x) hD.hasFDerivAt).add (hu.differentiable (by simp) (t,x)).hasFDerivAt
    have h := slice_derivative hZ.differentiableAt
    rw [hZ.fderiv] at h
    exact h
  apply hder.congr_deriv
  have ht : fderiv ℝ (timePartial u) (t,x) (0,x) = fderiv ℝ D (t,x) (0,x) (1,0) := by
    change fderiv ℝ (fun z => D z (1,0)) _ _ = _
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  have hfinite (n : ℕ) : ContDiff ℝ n u := hu.of_le (mod_cast le_top)
  have h₂ : ContDiff ℝ 2 u := hfinite 2
  rw [spaceDilation,ht,(h₂.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1,0) (0,x)]

theorem differentiate_compact_integral {U V : SpaceTime → ℝ}
    (hU : Continuous U) (hV : Continuous V)
    (dU : ∀ t x, HasDerivAt (fun s => U (s,x)) (V (t,x)) t)
    {K : Set Space} (hK : IsCompact K) (hs : ∀ t, Function.support (fun x => U (t,x)) ⊆ K) (t : ℝ) :
    Integrable (fun x => V (t,x)) volume ∧
    HasDerivAt (fun s => ∫ x, U (s,x)) (∫ x, V (t,x)) t := by
  have hu (s : ℝ) : Continuous (fun x => U (s,x)) := hU.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun x => V (t,x)) := hV.comp (continuous_const.prodMk continuous_id)
  have hcomp : HasCompactSupport (fun x => U (t,x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hs t) hK.isClosed)
  obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ) (a := t-1) (b := t+1)).prod hK
    |>.exists_bound_of_continuousOn hV.continuousOn
  let bound := K.indicator (fun _ : Space => C)
  have hbound : Integrable bound volume := by
    exact (integrable_indicator_iff hK.measurableSet).mpr
      (continuousOn_const.integrableOn_compact hK)
  have hzero (x : Space) (hx : x ∉ K) (s : ℝ) : V (s,x) = 0 := by
    have he : (fun y => U (y,x)) = fun _ : ℝ => 0 :=
      funext fun y => Function.notMem_support.mp (fun h => hx (hs y h))
    have he' := dU s x
    rw [he] at he'
    exact he'.unique (hasDerivAt_const _ _)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t-1) (t+1))
    (F := fun s x => U (s,x)) (F' := fun s x => V (s,x))
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun s => (hu s).aestronglyMeasurable)
    ((hu t).integrable_of_hasCompactSupport hcomp) hv.aestronglyMeasurable _ hbound
    (Eventually.of_forall fun x s _ => dU s x)
  filter_upwards with x
  intro s hst
  by_cases hx : x ∈ K
  · rw [show bound x = C from indicator_of_mem hx (fun _ : Space => C)]
    exact hC (s,x) ⟨⟨hst.1.le,hst.2.le⟩,hx⟩
  · simp [bound,hx,hzero x hx]

def radialMomentum (R : ℝ) (p ψ : SpaceTime → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Space, radialWeight R x*(p (t,x)*spaceDilation ψ (t,x))

def momentumRate (R : ℝ) (p ψ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  radialWeight R z.2*(timePartial p z * spaceDilation ψ z + p z * spaceDilation (timePartial ψ) z)

/-- Compact support is needed only for p, uniform in time; ψ may be noncompact. -/
theorem radialMomentum_derivative {R : ℝ} (hR : 0 < R) {p ψ : SpaceTime → ℝ}
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ) {K : Set Space} (hK : IsCompact K)
    (hs : ∀ t, Function.support (fun x => p (t,x)) ⊆ K) (t : ℝ) :
    Integrable (fun x => momentumRate R p ψ (t,x)) volume ∧
    HasDerivAt (radialMomentum R p ψ) (∫ x, momentumRate R p ψ (t,x)) t := by
  let U (z : SpaceTime) := radialWeight R z.2*(p z*spaceDilation ψ z)
  have hθ : Continuous (fun z : SpaceTime => radialWeight R z.2) :=
    (radialWeight_lipschitz hR).continuous.comp continuous_snd
  have hsd := (smooth_spaceDilation hψ).continuous
  have hU : Continuous U := hθ.mul (hp.continuous.mul hsd)
  have hV : Continuous (momentumRate R p ψ) :=
    hθ.mul (((smooth_timePartial hp).continuous.mul hsd).add
      (hp.continuous.mul (smooth_spaceDilation (smooth_timePartial hψ)).continuous))
  apply differentiate_compact_integral hU hV _ hK _ t
  · intro s x
    have h := ((slice_derivative (hp.differentiable (by simp) (s,x))).mul
      (spaceDilation_time_derivative hψ s x)).const_mul (radialWeight R x)
    exact h
  · intro s x hx
    apply hs s
    intro h
    apply hx
    simp [U,h]

end ChaplyginBlowup.Acoustic
