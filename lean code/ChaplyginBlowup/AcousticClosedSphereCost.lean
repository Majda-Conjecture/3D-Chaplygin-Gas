import ChaplyginBlowup.MorawetzPositive
import ChaplyginBlowup.AcousticCompactWorkFactors

/-! The actual positive sphere cost of the closed-time radial law. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1400000 in
/-- A continuous slab potential with common compact support has the actual
integrable sphere term in the signed momentum law. Its integral is the
positive Morawetz surface cost on the original time measure. -/
theorem closedSphereCost_integrable {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {c : SpaceTime → ℝ} (U : Variables ℝ) (hM : Measurable c)
    (hc : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, 0 < c (t,x)) (hΨ : Continuous U.potential)
    {K : Set Space} (hK : IsCompact K)
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K, U.potential (t,x) = 0) :
    let s (t : ℝ) := (1/(2*R^2))*∫ x, (c (t,x))⁻¹*(U.potential (t,x))^2 ∂surfaceMeasure R
    Integrable s (timeMeasure T) ∧ (0 ≤ᵐ[timeMeasure T] s) ∧
      surfaceMass (timeMeasure T) R c U = ∫⁻ t, ENNReal.ofReal (s t) ∂timeMeasure T := by
  intro s
  let τ := timeMeasure T
  let k := (1:ℝ)/(2*R^2)
  let F (z : SpaceTime) := (c z)⁻¹*(U.potential z)^2
  let clamp (z : SpaceTime) : SpaceTime := ((projIcc 0 T hT z.1 : ℝ),z.2)
  let H := F ∘ clamp
  have hk : 0 < k := by dsimp [k]; positivity
  let _ : IsFiniteMeasure (surfaceMeasure R) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hC : Continuous clamp :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hCl (z : SpaceTime) : clamp z ∈ Icc 0 T ×ˢ (univ : Set Space) :=
    ⟨(projIcc 0 T hT z.1).property,trivial⟩
  have hF : ContinuousOn F (Icc 0 T ×ˢ (univ : Set Space)) :=
    (hc.inv₀ (fun z hz => (hn z.1 hz.1 z.2).ne')).mul (hΨ.continuousOn.pow 2)
  have hH : Continuous H := hF.comp_continuous hC hCl
  have he (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : H (t,x) = F (t,x) := by
    simp only [H,Function.comp_apply,clamp,projIcc_of_mem hT ht]
  have hz (t : ℝ) (x : Space) (hx : x ∉ K) : H (t,x) = 0 := by
    change (c (clamp (t,x)))⁻¹*(U.potential (clamp (t,x)))^2 = 0
    simp [clamp,hS _ (projIcc 0 T hT t).property x hx]
  have hInt (t : ℝ) : Integrable (fun x => H (t,x)) (surfaceMeasure R) := by
    apply (hH.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (hz t x h)
  let j (t : ℝ) := k*∫ x, H (t,x) ∂surfaceMeasure R
  have hj : Continuous j := by
    have happ (t : ℝ) : (∫ x in K, H (t,x) ∂surfaceMeasure R) = ∫ x, H (t,x) ∂surfaceMeasure R :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (hz t)
    simpa only [j,← happ] using (continuous_parametric_integral_of_continuous
      (μ := surfaceMeasure R) (f := fun t x => H (t,x)) hH hK).const_mul k
  have ht : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hjs : j =ᵐ[τ] s := by
    filter_upwards [ht] with t ht'
    exact congrArg (k * ·) (integral_congr_ae (Eventually.of_forall (he t ht')))
  have hjI : Integrable j τ := by
    change Integrable j ((volume : Measure ℝ).restrict (Ioc 0 T))
    rw [restrict_Ioc_eq_restrict_Icc]
    exact hj.continuousOn.integrableOn_compact isCompact_Icc
  have hPos (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : 0 ≤ F (t,x) := by
    exact mul_nonneg (inv_nonneg.mpr (hn t ht x).le) (sq_nonneg _)
  refine ⟨hjI.congr hjs,ht.mono (fun t ht' => mul_nonneg hk.le (integral_nonneg (hPos t ht'))),?_⟩
  rw [surfaceMass_time τ hR hM hΨ.measurable]
  have hsk : ENNReal.ofReal k = (2*ENNReal.ofReal (R^2))⁻¹ := by
    rw [show k = (2*R^2)⁻¹ by simp [k],ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_mul (by norm_num)]
    norm_num
  apply lintegral_congr_ae
  filter_upwards [ht] with t ht'
  have hIF := (hInt t).congr (Eventually.of_forall (he t ht'))
  change _ = ENNReal.ofReal (k*∫ x, F (t,x) ∂surfaceMeasure R)
  rw [ENNReal.ofReal_mul hk.le,hsk,ofReal_integral_eq_lintegral_ofReal hIF (Eventually.of_forall (hPos t ht'))]
  rfl

end ChaplyginBlowup.Acoustic
