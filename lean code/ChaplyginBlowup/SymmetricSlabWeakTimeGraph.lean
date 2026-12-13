import ChaplyginBlowup.SymmetricSlabStrongWeakIdentity
import ChaplyginBlowup.SpatialTestDerivative
import ChaplyginBlowup.TimeSobolevWeak

/-! A weak solution with actual first spatial derivatives has the
Bochner time graph of the original equation, with its original source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace ENNReal

namespace ChaplyginBlowup
open TimeSobolev Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 6700000 in
theorem SymmetricSlabCoefficients.IsWeakEvolution.mem_H1_of_spatialDerivatives
    {T : ℝ} (hT : 0 < T) {S : SymmetricSlabCoefficients T K} {x : L²}
    {F y R : TimeL2 T L²} (hY : S.IsWeakEvolution ⊤ x F y)
    (D : Fin 3 → TimeL2 T L²)
    (hD : ∀ᵐ t ∂timeMeasure T, ∀ i, IsSpatialWeakDerivative (axis i) (y t) (D i t))
    (hR : ∀ᵐ t ∂timeMeasure T, R t = (∑ i, S.principalOperator t i (D i t))+S.lower t (y t)+F t) :
    WithLp.toLp 2 (y,R) ∈ H1 (E := L²) T := by
  let μ := timeMeasure T
  apply mem_H1_of_weak_time_test hT y R
  intro χ
  have hχ := χ.contDiff.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hZero (t : ℝ) (ht : t ∉ Ioo 0 T) : χ t = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact ht (χ.tsupport_subset (subset_tsupport _ h))
  apply ext_inner_right ℝ
  intro z
  refine (denseRange_spatialTestL2 (K := K)).induction_on z
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro ψ
  let w := spatialTestL2 ψ
  let W (i : Fin 3) := spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) ψ)
  let φ (t : ℝ) := χ t • w
  let dφ (t : ℝ) (i : Fin 3) := χ t • W i
  let φ' (t : ℝ) := deriv (χ : ℝ → ℝ) t • w
  have hf (t : ℝ) (_ : t ∈ Icc 0 T) : HasDerivAt φ (φ' t) t :=
    ((hχ.differentiable (by norm_num) t).hasDerivAt).smul_const w
  have hC : ContinuousOn φ (Icc 0 T) := hχ.continuous.continuousOn.smul continuousOn_const
  have hC' : ContinuousOn φ' (Icc 0 T) := hχ.continuous_deriv_one.continuousOn.smul continuousOn_const
  have hφT : φ T = 0 := by simp only [φ,hZero T (fun h => lt_irrefl _ h.2),zero_smul]
  have hφ0 : φ 0 = 0 := by simp only [φ,hZero 0 (fun h => lt_irrefl _ h.1),zero_smul]
  have hW (i : Fin 3) : IsSpatialWeakDerivative (axis i) w (W i) :=
    spatialTestL2_hasWeakDerivative (axis i) ψ
  have hφD (t : ℝ) (_ : t ∈ Icc 0 T) (i : Fin 3) : IsSpatialWeakDerivative (axis i) (φ t) (dφ t i) := by
    intro p
    simp only [φ,dφ,real_inner_smul_left,hW i p,mul_neg]
  obtain ⟨a,ha,hE⟩ := hY.2 φ φ' dφ hf hC' hφT (fun _ _ => Submodule.mem_top) hφD
    (fun _ => hχ.continuous.continuousOn.smul continuousOn_const)
  have hTerm₁ : ⟪∫ t, deriv (χ : ℝ → ℝ) t • y t ∂μ,w⟫ = ⟪y,continuousTimeL2 hC'⟫ := by
    rw [timeIntegral_smul_inner y hχ.continuous_deriv_one.continuousOn,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [continuousTimeL2_ae hC'] with t ht
    rw [ht]
    exact (real_inner_smul_right _ _ _).symm
  have hTerm₂ : ⟪∫ t, χ t • R t ∂μ,w⟫ = ⟪y,a⟫ + ⟪F,continuousTimeL2 hC⟫ := by
    rw [timeIntegral_smul_inner R hχ.continuous.continuousOn,L2.inner_def,L2.inner_def,
      ← integral_add (L2.integrable_inner y a) (L2.integrable_inner F (continuousTimeL2 hC))]
    apply integral_congr_ae
    filter_upwards [hD,hR,ha,continuousTimeL2_ae hC,ae_restrict_mem
      (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))] with t hd hr ha hφ ht
    have hG := S.inner_generator_eq ⊤ (Ioc_subset_Icc_self ht) (by simp) (fun i => D i t)
      (dφ t) hd (hφD t (Ioc_subset_Icc_self ht))
    rw [hr,ha,hφ,hG,inner_add_left]
    simp only [φ,real_inner_smul_right]
    ring
  change ⟪(∫ t, deriv (χ : ℝ → ℝ) t • y t ∂μ)+(∫ t, χ t • R t ∂μ),w⟫ = ⟪0,w⟫
  rw [inner_add_left,hTerm₁,hTerm₂,inner_zero_left]
  simpa only [hφ0,inner_zero_right,add_zero,add_assoc] using hE

end ChaplyginBlowup
