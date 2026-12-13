import ChaplyginBlowup.SymmetricSlabWeakExistence
import ChaplyginBlowup.SymmetricSlabMollifiedSource
import ChaplyginBlowup.SymmetricMollifiedPairing
import ChaplyginBlowup.TimeWeakCauchyTrace
import ChaplyginBlowup.ProjectedSpatialMollifier

/-! Spatial smoothing gives a genuine time Sobolev trajectory and the original initial trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 5700000 in
theorem SymmetricSlabCoefficients.exists_mollifiedH1 {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T K) (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (x : L²) (F y : TimeL2 T L²) (hY : S.IsWeakEvolution W x F y) :
    let J := (spatialMollifier n).comp W.starProjection
    let D (i : Fin 3) := (spatialMollifierDerivative n (axis i)).comp W.starProjection
    ∃ u : H1 (E := L²) T,
      (u : Graph T L²).fst = J.compLpL 2 (timeMeasure T) y ∧
      trace hT u (leftEndpoint hT.le) = J x ∧
      ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc 0 T,
        (u : Graph T L²).snd t =
          (∑ i, (D i (S.principalOperator t i (y t)) - J (S.differentiatedPrincipal t ht i (y t)))) +
          J (S.lower t (y t)) + J (F t) := by
  intro J D
  obtain ⟨R,hR⟩ := S.exists_mollifiedSource n W y F
  let μ := timeMeasure T
  let z := J.compLpL 2 μ y
  have hJmem (v : L²) : J v ∈ W := projectedSpatialMollifier_mem n W hW v
  have hJpair (u v : L²) : ⟪J u,v⟫ = ⟪u,J v⟫ :=
    (projectedMollifier_inner n W hW u v).symm
  have hTime {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχT : χ T = 0) :
      (∫ t, (deriv χ t) • z t ∂μ) + (∫ t, χ t • R t ∂μ) + χ 0 • J x = 0 := by
    apply ext_inner_right ℝ
    intro v
    let φ (t : ℝ) := χ t • J v
    let φ' (t : ℝ) := deriv χ t • J v
    let dφ (t : ℝ) (i : Fin 3) := χ t • D i v
    have hφ (t : ℝ) (_ : t ∈ Icc 0 T) : HasDerivAt φ (φ' t) t :=
      ((hχ.differentiable (by norm_num) t).hasDerivAt).smul_const (J v)
    have hφC : ContinuousOn φ (Icc 0 T) := hχ.continuous.continuousOn.smul continuousOn_const
    have hφ'C : ContinuousOn φ' (Icc 0 T) := hχ.continuous_deriv_one.continuousOn.smul continuousOn_const
    have hφT : φ T = 0 := by simp [φ,hχT]
    have hφW (t : ℝ) (_ : t ∈ Icc 0 T) : φ t ∈ W := W.smul_mem _ (hJmem v)
    have hφD (t : ℝ) (_ : t ∈ Icc 0 T) (i : Fin 3) : IsSpatialWeakDerivative (axis i) (φ t) (dφ t i) := by
      intro η
      have hh := spatialMollifier_hasWeakDerivative n (axis i) (W.starProjection v)
      change IsSpatialWeakDerivative (axis i) (J v) (D i v) at hh
      simp only [φ,dφ,real_inner_smul_left,hh η,mul_neg]
    obtain ⟨a,ha,htest⟩ := hY.2 φ φ' dφ hφ hφ'C hφT hφW hφD
      (fun i => hχ.continuous.continuousOn.smul continuousOn_const)
    have h₁ : ⟪∫ t, (deriv χ t) • z t ∂μ,v⟫ = ⟪y,continuousTimeL2 hφ'C⟫ := by
      rw [timeIntegral_smul_inner z hχ.continuous_deriv_one.continuousOn,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [J.coeFn_compLpL (μ := μ) y,continuousTimeL2_ae hφ'C] with t hz ht
      change z t = J (y t) at hz
      rw [hz,ht]
      change deriv χ t * ⟪J (y t),v⟫ = ⟪y t,(deriv χ t) • J v⟫
      rw [real_inner_smul_right,hJpair]
    have h₂ : ⟪∫ t, χ t • R t ∂μ,v⟫ =
        ⟪y,a⟫ + ⟪F,continuousTimeL2 hφC⟫ := by
      rw [timeIntegral_smul_inner R hχ.continuous.continuousOn,L2.inner_def,L2.inner_def,
        ← integral_add (L2.integrable_inner (𝕜 := ℝ) y a)
          (L2.integrable_inner (𝕜 := ℝ) F (continuousTimeL2 hφC))]
      apply integral_congr_ae
      filter_upwards [hR,ha,continuousTimeL2_ae hφC,(mem_timeSubspace_iff W y).mp hY.1,
        ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
        with t hRt hat hφt hy hMem
      have ht := Ioc_subset_Icc_self hMem
      rw [hRt ht,hat,hφt]
      change _ = ⟪y t,S.onSobolevTest W t (χ t • J v) (fun i => χ t • D i v)⟫ +
        ⟪F t,χ t • J v⟫
      rw [S.onSobolevTest_smul W ht,real_inner_smul_right,real_inner_smul_right,
        S.onMollifiedTest_inner n W hW ht hy v,inner_add_left]
      rw [hJpair (F t) v]
      ring
    have h₃ : ⟪χ 0 • J x,v⟫ = ⟪x,φ 0⟫ := by
      change ⟪χ 0 • J x,v⟫ = ⟪x,χ 0 • J v⟫
      rw [real_inner_smul_left,real_inner_smul_right,hJpair]
    rw [inner_add_left,inner_add_left,h₁,h₂,h₃,inner_zero_left]
    linarith only [htest]
  have hInt (χ : 𝓓(timeInterior T, ℝ)) :
      (∫ t, deriv (χ : ℝ → ℝ) t • z t ∂μ) + (∫ t, χ t • R t ∂μ) = 0 := by
    have hZero (t : ℝ) (ht : t ∉ Ioo 0 T) : χ t = 0 := by
      apply Function.notMem_support.mp
      intro hs
      exact ht (χ.tsupport_subset (subset_tsupport _ hs))
    have h := hTime (χ.contDiff.of_le (by simp)) (hZero T (fun hh => lt_irrefl _ hh.2))
    simpa only [hZero 0 (fun hh => lt_irrefl _ hh.1),zero_smul,add_zero] using h
  let χ (t : ℝ) := 1 - t/T
  have hχ : ContDiff ℝ 1 χ := contDiff_const.sub (contDiff_id.div_const T)
  have hχT : χ T = 0 := by simp [χ,hT.ne']
  have hDer (t : ℝ) : deriv χ t = -(1/T) :=
    (hasDerivAt_affine_time_test T t).deriv
  have hBoundary : (∫ t, (-(1/T):ℝ) • z t ∂μ) + (∫ t, (1-t/T:ℝ) • R t ∂μ) + J x = 0 := by
    simpa only [hDer,show χ 0 = 1 by simp [χ],one_smul] using hTime hχ hχT
  obtain ⟨w,hw,htr⟩ := exists_H1_trace_of_weakCauchy_tests hT z R (J x) hInt hBoundary
  refine ⟨w,?_,htr,?_⟩
  · rw [hw]
    rfl
  · rw [hw]
    exact hR

end ChaplyginBlowup
