import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.SymmetricPhysicalTesting
import ChaplyginBlowup.TimeSobolevWeak

/-! Separate the weak balance in the actual Bochner time and spatial
fields. The flux term is retained in divergence form. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 8700000 in
theorem WeakBalanceOn.tensor_test {T : ℝ}
    {u b : SpaceTime → ℝ} {V : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U B : TimeL2 T ScalarL2) (A : TimeL2 T (HilbertSpatialL2 Space))
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] U t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => V (t,x)) =ᵐ[volume] A t)
    (hB : ∀ᵐ t ∂timeMeasure T, (fun x => b (t,x)) =ᵐ[volume] B t)
    (χ : 𝓓(timeInterior T, ℝ)) (ψ : SpatialTest ℝ) :
    (∫ t, deriv (χ : ℝ → ℝ) t*⟪U t,spatialTestL2 ψ⟫-
      χ t*⟪A t,testGradient volume ψ⟫+χ t*⟪B t,spatialTestL2 ψ⟫ ∂timeMeasure T) = 0 := by
  let τ := timeMeasure T
  let d := deriv (χ : ℝ → ℝ)
  let φ (z : SpaceTime) := χ z.1*ψ z.2
  have hφ : ContDiff ℝ ∞ φ :=
    (χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  have hs : Function.support φ ⊆ tsupport (χ : ℝ → ℝ) ×ˢ tsupport (ψ : Space → ℝ) := by
    intro z hz
    have hn : χ z.1*ψ z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (fun he => hn (by rw [he,zero_mul])),
      subset_tsupport _ (fun he => hn (by rw [he,mul_zero]))⟩
  have hts : tsupport φ ⊆ tsupport (χ : ℝ → ℝ) ×ˢ tsupport (ψ : Space → ℝ) :=
    closure_minimal hs ((isClosed_tsupport _).prod (isClosed_tsupport _))
  have hK : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (χ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact) hs
  have hTφ : tsupport φ ⊆ Prod.fst ⁻¹' Ioo 0 T := fun z hz => χ.tsupport_subset (hts hz).1
  have hdt (t : ℝ) (x : Space) : timePartial φ (t,x) = d t*ψ x := by
    have hD := ((hφ.differentiable (by simp) (t,x)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t x)).hasDerivAt
    have hL : HasDerivAt (fun s => φ (s,x)) (timePartial φ (t,x)) t := by
      simpa only [Function.comp_def,timePartial,comp_apply,inl_apply] using hD
    exact hL.deriv.symm.trans (((χ.contDiff.differentiable (by simp) t).hasDerivAt).mul_const (ψ x)).deriv
  have hgrad (t : ℝ) (x : Space) : spatialGradient φ (t,x) = χ t • gradient ψ x := by
    rw [spatialGradient_slice (hφ.differentiable (by simp) (t,x))]
    change gradient (fun y => χ t*ψ y) x = _
    unfold gradient
    rw [fderiv_const_mul (ψ.contDiff.differentiable (by simp) x),map_smul]
  let E := balanceTest u V b φ
  let S : Set SpaceTime := Prod.fst ⁻¹' Ioc 0 T
  obtain ⟨hE,hZero⟩ := h φ hφ hK hTφ
  have hMeasure : τ.prod (volume : Measure Space) = (volume : Measure SpaceTime).restrict S :=
    timeSlab_prod_eq_restrict T
  have hE₁ : Integrable E (τ.prod volume) := by rw [hMeasure]; exact hE.integrableOn
  have hSupport : S.indicator E = E := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · have hn : z ∉ tsupport φ := fun ht => hz ⟨(hTφ ht).1,(hTφ ht).2.le⟩
      rw [indicator_of_notMem hz]
      simp [E,balanceTest,timePartial,spatialGradient,fderiv_of_notMem_tsupport ℝ hn,image_eq_zero_of_notMem_tsupport hn]
  have hE₀ : ∫ z, E z ∂τ.prod volume = 0 := by
    rw [hMeasure,← integral_indicator (measurableSet_Ioc.preimage measurable_fst),hSupport]
    exact hZero
  rw [integral_prod _ hE₁] at hE₀
  let y := spatialTestL2 ψ
  let g := testGradient volume ψ
  have hSlice : ∀ᵐ t ∂τ, (∫ x, E (t,x)) =
      d t*⟪U t,y⟫-χ t*⟪A t,g⟫+χ t*⟪B t,y⟫ := by
    filter_upwards [hU,hV,hB] with t ht hv hb
    have hP := L2.integrable_inner (𝕜 := ℝ) (U t) y
    have hQ := L2.integrable_inner (𝕜 := ℝ) (B t) y
    have hG := L2.integrable_inner (𝕜 := ℝ) (A t) g
    calc
      _ = ∫ x, d t*⟪U t x,y x⟫-χ t*⟪A t x,g x⟫+χ t*⟪B t x,y x⟫ := by
        apply integral_congr_ae
        filter_upwards [ht,hv,hb,spatialTestL2_ae ψ,testGradient_ae volume ψ] with x hx hvx hbx hy hg
        simp only [E,balanceTest,hdt,hgrad,φ,hx,hvx,hbx,y,g,hy,hg,Real.inner_apply,real_inner_smul_right]
        ring
      _ = _ := by
        let f (x : Space) : ℝ := d t*⟪U t x,y x⟫
        let k (x : Space) : ℝ := χ t*⟪A t x,g x⟫
        let l (x : Space) : ℝ := χ t*⟪B t x,y x⟫
        have hf : Integrable f volume := hP.const_mul _
        have hk : Integrable k volume := hG.const_mul _
        have hl : Integrable l volume := hQ.const_mul _
        have hSub : (∫ x, (f-k) x) = (∫ x, f x)-(∫ x, k x) := integral_sub hf hk
        change (∫ x, (f-k) x+l x) = _
        rw [integral_add (hf.sub hk) hl,hSub]
        simp only [f,k,l,integral_const_mul,← L2.inner_def]
  exact (integral_congr_ae (EventuallyEq.symm hSlice)).trans hE₀

end ChaplyginBlowup.Acoustic
