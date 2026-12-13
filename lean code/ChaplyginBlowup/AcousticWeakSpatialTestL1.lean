import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.SymmetricPhysicalTesting
import ChaplyginBlowup.TimeWeakScalarPrimitive

/-! The original spatial weak balance can be tested at a fixed spatial test
with merely integrable rates after the cutoff in the manuscript. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

/-- For an integrable flux and source against a fixed spatial test, the
actual continuous time pairing is their primitive on every closed subwindow. -/
theorem WeakBalanceOn.spatial_test_timeCalculus_of_integrable {T : ℝ} (hT : 0 < T)
    {u b : SpaceTime → ℝ} {V : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u V b)
    (φ : ScalarTest) {U : ℝ → ℝ} (hU : ContinuousOn U (Icc 0 T))
    (hRep : ∀ᵐ t ∂timeMeasure T, U t = ∫ x, φ x * u (t,x))
    (hu : Integrable (fun z : SpaceTime => φ z.2 * u z) ((timeMeasure T).prod volume))
    (hb : Integrable (fun z : SpaceTime => φ z.2 * b z) ((timeMeasure T).prod volume))
    (hV : Integrable (fun z : SpaceTime => ⟪V z,gradient φ z.2⟫) ((timeMeasure T).prod volume)) :
    let w (t : ℝ) := (∫ x, φ x * b (t,x)) - ∫ x, ⟪V (t,x),gradient φ x⟫
    (∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t →
      U t-U s = ∫ r in s..t, w r) ∧
    ∀ᵐ t ∂timeMeasure T, HasDerivAt U (w t) t := by
  intro w
  apply weak_time_scalar_primitive hT hU (hb.integral_prod_left.sub hV.integral_prod_left)
  intro χ
  let τ := timeMeasure T
  let d := deriv (χ : ℝ → ℝ)
  let θ (z : SpaceTime) := χ z.1 * φ z.2
  have hθ : ContDiff ℝ ∞ θ := (χ.contDiff.comp contDiff_fst).mul (φ.contDiff.comp contDiff_snd)
  have hSupp : Function.support θ ⊆ tsupport (χ : ℝ → ℝ) ×ˢ tsupport (φ : Space → ℝ) := by
    intro z hz
    have hn : χ z.1 * φ z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (fun e => hn (by rw [e,zero_mul])),
      subset_tsupport _ (fun e => hn (by rw [e,mul_zero]))⟩
  have hs := closure_minimal hSupp ((isClosed_tsupport _).prod (isClosed_tsupport _))
  have hK : HasCompactSupport θ := HasCompactSupport.of_support_subset_isCompact
    (χ.hasCompactSupport.isCompact.prod φ.hasCompactSupport.isCompact) hSupp
  have hTθ : tsupport θ ⊆ Prod.fst ⁻¹' Ioo 0 T := fun z hz => χ.tsupport_subset (hs hz).1
  have ht (t : ℝ) (x : Space) : timePartial θ (t,x) = d t*φ x := by
    have hd := ((hθ.differentiable (by simp) (t,x)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t x)).hasDerivAt
    have he : HasDerivAt (fun r => θ (r,x)) (timePartial θ (t,x)) t := by
      simpa only [Function.comp_def,timePartial,comp_apply,inl_apply] using hd
    exact he.deriv.symm.trans (((χ.contDiff.differentiable (by simp) t).hasDerivAt).mul_const (φ x)).deriv
  have hx (t : ℝ) (x : Space) : spatialGradient θ (t,x) = χ t • gradient φ x := by
    rw [spatialGradient_slice (hθ.differentiable (by simp) (t,x))]
    change gradient (fun y => χ t*φ y) x = _
    unfold gradient
    rw [fderiv_const_mul (φ.contDiff.differentiable (by simp) x),map_smul]
  have hD : Continuous d :=
    (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
  have hdm : MemLp d ∞ τ := hD.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv
  have hχm : MemLp (χ : ℝ → ℝ) ∞ τ :=
    χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  let E := balanceTest u V b θ
  let S : Set SpaceTime := Prod.fst ⁻¹' Ioc 0 T
  obtain ⟨hI,h0⟩ := h θ hθ hK hTθ
  have hMeasure : τ.prod (volume : Measure Space) = (volume : Measure SpaceTime).restrict S :=
    timeSlab_prod_eq_restrict T
  have hI' : Integrable E (τ.prod volume) := by rw [hMeasure]; exact hI.integrableOn
  have hSupport : S.indicator E = E := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz E
    · have hn : z ∉ tsupport θ := fun hmem => hz ⟨(hTθ hmem).1,(hTθ hmem).2.le⟩
      rw [indicator_of_notMem hz]
      simp [E,balanceTest,timePartial,spatialGradient,fderiv_of_notMem_tsupport ℝ hn,
        image_eq_zero_of_notMem_tsupport hn]
  have h0' : ∫ z, E z ∂τ.prod volume = 0 := by
    rw [hMeasure,← integral_indicator (measurableSet_Ioc.preimage measurable_fst),hSupport]
    exact h0
  have hIntU : Integrable (fun t => d t * U t) τ :=
    (hu.integral_prod_left.mul_of_top_right hdm).congr
      (hRep.mono fun t ht' => congrArg (d t * ·) ht'.symm)
  have hIntW : Integrable (fun t => χ t * w t) τ :=
    (hb.integral_prod_left.sub hV.integral_prod_left).mul_of_top_right hχm
  change (∫ t, d t * U t ∂τ) + (∫ t, χ t * w t ∂τ) = 0
  rw [← integral_add hIntU hIntW,← h0',integral_prod _ hI']
  apply integral_congr_ae
  filter_upwards [hRep,hu.prod_right_ae,hb.prod_right_ae,hV.prod_right_ae] with t hUT hUt hbt hVt
  have hE : (fun x => E (t,x)) = fun x => d t*(φ x*u (t,x))+
      χ t*(φ x*b (t,x)-⟪V (t,x),gradient φ x⟫) := by
    funext x
    simp only [E,balanceTest,ht,hx,θ,real_inner_smul_right]
    ring
  have h₁ : Integrable (fun x => d t*(φ x*u (t,x))) volume := hUt.const_mul _
  have h₂ : Integrable (fun x => φ x*b (t,x)-⟪V (t,x),gradient φ x⟫) volume := hbt.sub hVt
  have h₃ : Integrable (fun x => χ t*(φ x*b (t,x)-⟪V (t,x),gradient φ x⟫)) volume := h₂.const_mul _
  rw [hE,integral_add h₁ h₃,integral_const_mul,integral_const_mul,integral_sub hbt hVt,hUT]

end ChaplyginBlowup.Acoustic
