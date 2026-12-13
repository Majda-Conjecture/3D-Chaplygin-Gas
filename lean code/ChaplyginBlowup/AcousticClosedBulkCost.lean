import ChaplyginBlowup.AcousticCompactWorkFactors
import ChaplyginBlowup.MorawetzPositive

/-! The true positive volume cost of the weak radial momentum law after
one compact spatial convolution. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem integrable_closed_support {T : ℝ} {K : Set Space} (hK : IsCompact K)
    {W : SpaceTime → ℝ} (hW : ContinuousOn W (Icc 0 T ×ˢ (univ : Set Space)))
    (hs : ∀ t ∈ Icc 0 T, ∀ x ∉ K, W (t,x) = 0) :
    Integrable W ((timeMeasure T).prod volume) := by
  let τ := timeMeasure T
  let S := (univ : Set ℝ) ×ˢ K
  have hS : MeasurableSet S := MeasurableSet.univ.prod hK.measurableSet
  have he : τ = (volume : Measure ℝ).restrict (Icc 0 T) := restrict_Ioc_eq_restrict_Icc
  have hi : IntegrableOn W S (τ.prod volume) := by
    unfold IntegrableOn
    dsimp only [S]
    rw [← Measure.prod_restrict,Measure.restrict_univ,he,Measure.prod_restrict]
    exact (hW.mono (prod_mono Subset.rfl (subset_univ _))).integrableOn_compact (isCompact_Icc.prod hK)
  refine ((integrable_indicator_iff hS).mpr hi).congr ?_
  have hτ : ∀ᵐ t ∂τ, t ∈ Icc 0 T := he ▸ ae_restrict_mem (μ := volume) measurableSet_Icc
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hτ]
    with z hz
  by_cases hx : z.2 ∈ K
  · exact indicator_of_mem (show z ∈ S from ⟨mem_univ _,hx⟩) W
  · rw [indicator_of_notMem (show z ∉ S from fun h => hx h.2),hs z.1 hz z.2 hx]

set_option maxHeartbeats 1600000 in
/-- The signed law uses the same positive ball and tangential bulk terms
on the original time measure. They are integrable before taking a weak limit. -/
theorem closedBulkCost_integrable {T R : ℝ} (hR : 0 < R)
    {c : SpaceTime → ℝ} (U : Variables ℝ)
    (hc : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, 0 < c (t,x)) (hP : Continuous U.p) (hQ : Continuous U.q)
    {K : Set Space} (hK : IsCompact K)
    (hS : ∀ t ∈ Icc 0 T, ∀ x ∉ K, U.p (t,x) = 0 ∧ U.q (t,x) = 0) :
    let B (z : SpaceTime) := radialBulk R (c z)⁻¹ ((c z)^3) (U.p z) z.2 (U.q z)
    let b (t : ℝ) := ∫ x, B (t,x)
    Integrable B ((timeMeasure T).prod volume) ∧ Integrable b (timeMeasure T) ∧
      (0 ≤ᵐ[timeMeasure T] b) ∧
      bulkMass (timeMeasure T) R c U = ∫⁻ t, ENNReal.ofReal (b t) ∂timeMeasure T := by
  intro B b
  let τ := timeMeasure T
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let O := {z : SpaceTime | R < ‖z.2‖}
  let m (z : SpaceTime) := max ‖z.2‖ R
  let Q (z : SpaceTime) := U.q z - (⟪z.2,U.q z⟫/(m z)^2) • z.2
  let A (z : SpaceTime) := (c z)⁻¹/m z*‖Q z‖^2
  let C (z : SpaceTime) := ((c z)^3*(U.p z)^2+(c z)⁻¹*‖U.q z‖^2)/(2*R)
  have hm : Continuous m := (continuous_norm.comp continuous_snd).max continuous_const
  have hm₀ (z : SpaceTime) : m z ≠ 0 := (hR.trans_le (le_max_right _ _)).ne'
  have ha : ContinuousOn (fun z => (c z)⁻¹) S := hc.inv₀ (fun z hz => (hn z.1 hz.1 z.2).ne')
  have hQc : Continuous Q := hQ.sub (((continuous_snd.inner hQ).div (hm.pow 2)
    (fun z => pow_ne_zero 2 (hm₀ z))).smul continuous_snd)
  have hAc : ContinuousOn A S := (ha.div hm.continuousOn (fun z _ => hm₀ z)).mul (hQc.continuousOn.norm.pow 2)
  have hCc : ContinuousOn C S := (((hc.pow 3).mul (hP.continuousOn.pow 2)).add
    (ha.mul (hQ.continuousOn.norm.pow 2))).div_const _
  have hAs (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : A (t,x) = 0 := by
    have hq := (hS t ht x hx).2
    simp [A,Q,hq]
  have hCs (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (hx : x ∉ K) : C (t,x) = 0 := by
    obtain ⟨hp,hq⟩ := hS t ht x hx
    simp [C,hp,hq]
  have hO : MeasurableSet O := measurableSet_lt measurable_const (continuous_norm.comp continuous_snd).measurable
  have he : B = O.indicator A + Oᶜ.indicator C := by
    funext z
    rw [Pi.add_apply,show B z = _ from radialBulk_eq hR _ _ _ _ _]
    by_cases hz : R < ‖z.2‖
    · have h := show z ∈ O from hz
      simp [h,hz,A,Q,m,tangentialPart,max_eq_left hz.le]
    · have h := show z ∉ O from hz
      simp [h,hz,C]
  have hBi : Integrable B (τ.prod volume) := by
    rw [he]
    exact ((integrable_closed_support hK hAc hAs).indicator hO).add
      ((integrable_closed_support hK hCc hCs).indicator hO.compl)
  have ht : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hPos (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : 0 ≤ B (t,x) := by
    have hnx := hn t ht x
    dsimp [B]
    rw [radialBulk_eq hR]
    split <;> positivity
  have hb : Integrable b τ := hBi.integral_prod_left
  have hb₀ : 0 ≤ᵐ[τ] b := ht.mono fun t ht' => integral_nonneg (hPos t ht')
  have hB₀ : 0 ≤ᵐ[τ.prod volume] B := (Measure.quasiMeasurePreserving_fst.ae ht).mono
    (fun z hz => hPos z.1 hz z.2)
  refine ⟨hBi,hb,hb₀,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hb hb₀,← integral_prod B hBi,
    ofReal_integral_eq_lintegral_ofReal hBi hB₀]
  rfl

end ChaplyginBlowup.Acoustic
