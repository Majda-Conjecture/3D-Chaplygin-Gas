import ChaplyginBlowup.SymmetricSlabApproximation
import ChaplyginBlowup.TimeWeakEvolutionLimit
import ChaplyginBlowup.TimeSubspaceWeakLimit
import ChaplyginBlowup.TimeStrongMultiplication

/-! The original distributional Cauchy equation is obtained in time-space L². -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

def SymmetricSlabCoefficients.IsWeakEvolution {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W] (x : L²) (F y : TimeL2 T L²) : Prop :=
  y ∈ timeSubspace W T ∧
  ∀ (φ φ' : ℝ → L²) (dφ : ℝ → Fin 3 → L²)
    (hφ : ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t) (hφ' : ContinuousOn φ' (Icc 0 T)),
    φ T = 0 → (∀ t ∈ Icc 0 T, φ t ∈ W) →
    (∀ t ∈ Icc 0 T, ∀ i, IsSpatialWeakDerivative (axis i) (φ t) (dφ t i)) →
    (∀ i, ContinuousOn (fun t => dφ t i) (Icc 0 T)) →
    ∃ a : TimeL2 T L², (a : ℝ → L²) =ᵐ[timeMeasure T] (fun t => S.onSobolevTest W t (φ t) (dφ t)) ∧
      ⟪y,continuousTimeL2 hφ'⟫ + ⟪y,a⟫ +
      ⟪F,continuousTimeL2 (f := φ) (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)⟫ +
      ⟪x,φ 0⟫ = 0

theorem SymmetricSlabCoefficients.IsWeakEvolution.sub {T : ℝ} {S : SymmetricSlabCoefficients T K}
    {W : Submodule ℝ L²} [CompleteSpace W] {x x' : L²} {F F' y y' : TimeL2 T L²}
    (h : S.IsWeakEvolution W x F y) (h' : S.IsWeakEvolution W x' F' y') :
    S.IsWeakEvolution W (x-x') (F-F') (y-y') := by
  refine ⟨(timeSubspace W T).sub_mem h.1 h'.1,?_⟩
  intro φ φ' dφ hφ hφ' hφT hφW hφD hφDC
  obtain ⟨a,ha,hEq⟩ := h.2 φ φ' dφ hφ hφ' hφT hφW hφD hφDC
  obtain ⟨b,hb,hEq'⟩ := h'.2 φ φ' dφ hφ hφ' hφT hφW hφD hφDC
  have hba : b = a := Lp.ext (hb.trans ha.symm)
  rw [hba] at hEq'
  refine ⟨a,ha,?_⟩
  simp only [inner_sub_left]
  linarith only [hEq,hEq']

set_option maxHeartbeats 3500000 in
/-- The regularized spatial adjoints converge strongly in time L² on the
original Sobolev tests. -/
theorem SymmetricSlabCoefficients.exists_regularisedAdjoint_timeL2_limit {T : ℝ}
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (φ : ℝ → L²) (dφ : ℝ → Fin 3 → L²) (hφC : ContinuousOn φ (Icc 0 T))
    (hφW : ∀ t ∈ Icc 0 T, φ t ∈ W)
    (hφD : ∀ t ∈ Icc 0 T, ∀ i, IsSpatialWeakDerivative (axis i) (φ t) (dφ t i))
    (hφDC : ∀ i, ContinuousOn (fun t => dφ t i) (Icc 0 T)) :
    ∃ a : TimeL2 T L², (a : ℝ → L²) =ᵐ[timeMeasure T] (fun t => S.onSobolevTest W t (φ t) (dφ t)) ∧
      Tendsto (fun n => continuousTimeL2 (continuousOn_adjoint_path (S.regularised_continuousOn W n) hφC))
        atTop (𝓝 a) := by
  let R := S.regularised W
  let N (t : ℝ) := (∑ i, (S.principalBound i * ‖dφ t i‖ +
    (S.derivativeBound i * ‖axis i‖) * ‖φ t‖)) + S.lowerBound * ‖φ t‖
  have hNC : ContinuousOn N (Icc 0 T) :=
    (continuousOn_finsetSum _ fun i _ => ((hφDC i).norm.const_mul (S.principalBound i)).add
      (hφC.norm.const_mul (S.derivativeBound i * ‖axis i‖))).add (hφC.norm.const_mul S.lowerBound)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hNC
  have hAC (n : ℕ) : ContinuousOn (fun t => (R n t).adjoint (φ t)) (Icc 0 T) :=
    continuousOn_adjoint_path (S.regularised_continuousOn W n) hφC
  have hAL (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun n => (R n t).adjoint (φ t)) atTop (𝓝 (S.onSobolevTest W t (φ t) (dφ t))) :=
    S.tendsto_regularisedAdjoint W hW ht (hφW t ht) (dφ t) (hφD t ht)
  exact exists_continuousTimeL2_limit_of_bounded hAC (C := max B 0)
    (fun n t ht => (S.regularisedAdjoint_norm_le W hW n ht (hφW t ht) (dφ t) (hφD t ht)).trans
      ((le_abs_self (N t)).trans ((hB t ht).trans (le_max_left _ _)))) hAL

set_option maxHeartbeats 4900000 in
/-- The time-space weak solution uses the original coefficients, its prescribed
initial term and the same fixed spatial constraint as the approximate paths. -/
theorem exists_symmetricSlabWeakEvolution {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (F : TimeL2 T L²) (hFW : F ∈ timeSubspace W T)
    {x : L²} (hx : x ∈ W) :
    ∃ y : TimeL2 T L², S.IsWeakEvolution W x F y := by
  let J (n : ℕ) := (spatialMollifier n).comp W.starProjection
  let R := S.regularised W
  obtain ⟨f,hf,hfLim,M,hM,hFM⟩ := exists_continuousTimeL2_approximation F
  obtain ⟨B₀,u,hB₀,h₀,huW,huD,huB⟩ := exists_symmetricSlabApproximation hT S W hW hf hM hFM x
  have hJC (n : ℕ) : ContinuousOn (fun t => J n (f n t)) (Icc 0 T) :=
    (J n).continuous.comp_continuousOn (hf n)
  have hJNorm (n : ℕ) : ‖J n‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    simpa only [J,comp_apply,one_mul] using projectedSpatialMollifier_norm_apply_le n W z
  have hJLimit {z : L²} (hz : z ∈ W) :
      Tendsto (fun n => J n z) atTop (𝓝 z) := by
    simpa only [J,comp_apply,W.starProjection_eq_self_iff.2 hz] using spatialMollifier_tendsto z
  have hx₀ : Tendsto (fun n => u n 0) atTop (𝓝 x) :=
    (hJLimit hx).congr' (Eventually.of_forall fun n => (h₀ n).symm)
  let μ := timeMeasure T
  let A (n : ℕ) (_ : ℝ) := J n
  have hAM (n : ℕ) : MemLp (A n) ∞ μ :=
    memLp_top_of_timeContinuousOn (T := T) (E := L² →L[ℝ] L²) (f := A n) continuousOn_const
  have hAN (n : ℕ) : ∀ᵐ t ∂μ, ‖A n t‖ ≤ 1 := Eventually.of_forall fun _ => hJNorm n
  have hAL : ∀ᵐ t ∂μ, ∀ z : L²,
      Tendsto (fun n => A n t z) atTop (𝓝 (W.starProjection z)) :=
    Eventually.of_forall fun _ z => spatialMollifier_tendsto (W.starProjection z)
  obtain ⟨G,hG,hGL⟩ := exists_timeL2_limit_of_bounded_operator_action A hAM hAN
    (fun _ => W.starProjection) hAL F
  have hGF : G = F := by
    apply Lp.ext
    filter_upwards [hG,(mem_timeSubspace_iff W F).mp hFW] with t hT₁ hT₂
    exact hT₁.trans (W.starProjection_eq_self_iff.2 hT₂)
  rw [hGF] at hGL
  let Jt (n : ℕ) := (J n).compLpL 2 μ
  have hJG (n : ℕ) : boundedL2Multiplier (hAM n) F = Jt n F := by
    apply Lp.ext
    filter_upwards [boundedL2Multiplier_ae (hAM n) F,(J n).coeFn_compLpL (μ := μ) F]
      with t h₁ h₂
    exact h₁.trans h₂.symm
  simp only [hJG] at hGL
  let e (n : ℕ) := Jt n (continuousTimeL2 (hf n)-F)
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun n => norm_nonneg (e n))
      (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hfLim)
    have h := ((J n).norm_compLpL_le (p := 2) (μ := μ)).trans (hJNorm n)
    simpa only [e,one_mul] using (Jt n).le_of_opNorm_le h (continuousTimeL2 (hf n)-F)
  have hSource : Tendsto (fun n => continuousTimeL2 (hJC n)) atTop (𝓝 F) := by
    have h := (he.add hGL).congr' (Eventually.of_forall fun n => show
        e n + Jt n F = continuousTimeL2 (hJC n) by
      change Jt n (continuousTimeL2 (hf n)-F) + Jt n F = continuousTimeL2 (hJC n)
      rw [map_sub,sub_add_cancel]
      exact (continuousTimeL2_comp (hf n) (J n)).symm)
    simpa only [zero_add] using h
  obtain ⟨y,l,hl,_,_,hWeak,hTest⟩ := exists_timeWeakEvolutionLimit hT
    (S.regularised_continuousOn W) hJC huD hB₀ huB hx₀ F hSource
  let _ := hl
  have hUV (n : ℕ) : continuousTimeL2 (f := u n)
      (fun t ht => (huD n t ht).continuousAt.continuousWithinAt) ∈ timeSubspace W T := by
    apply (mem_timeSubspace_iff W _).mpr
    filter_upwards [continuousTimeL2_ae (f := u n) (fun t ht => (huD n t ht).continuousAt.continuousWithinAt),
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))] with t hRep ht
    rw [hRep]
    exact huW n t (Ioc_subset_Icc_self ht)
  refine ⟨y,mem_timeSubspace_of_weak_limit W hUV hWeak,?_⟩
  intro φ φ' dφ hφ hφ' hφT hφW hφD hφDC
  have hφC : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hAL₂⟩ := S.exists_regularisedAdjoint_timeL2_limit W hW φ dφ hφC hφW hφD hφDC
  exact ⟨a,ha,hTest φ φ' hφ hφ' hφT a hAL₂⟩

end ChaplyginBlowup
