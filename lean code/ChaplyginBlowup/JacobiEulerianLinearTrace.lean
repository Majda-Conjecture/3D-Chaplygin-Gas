import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.JacobiPhysicalTrace

/-! The Eulerian trace is forced by the physical velocity on the open
slab. Hence the linearity of that velocity also holds at both endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 5500000 in
theorem exists_jacobiEulerianLinearTrace {T : ℝ} (hT : 0 < T) {ρ : SpaceTime → ℝ}
    (hAc : (timeMeasure T).prod (volume : Measure Space) ≪ slabMassMeasure T ρ)
    {K : ℝ} (hK : 0 ≤ K)
    (V : MassSlabL2 T ρ → MassSlabL2 T ρ)
    (hSub : ∀ f g, V (f-g) = V f-V g)
    (hTrace : ∀ f, ∃ U : Trace T SpatialL2, ‖U‖ ≤ K*‖f‖ ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le U t x = V f (t,x)) :
    ∃ J : MassSlabL2 T ρ →L[ℝ] Trace T SpatialL2, ‖J‖ ≤ K ∧
      ∀ f, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceExtension hT.le (J f) t x = V f (t,x) := by
  choose U hBound hRep using hTrace
  have hDiff (f g : MassSlabL2 T ρ) : U (f-g) = U f-U g := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    have hV := Measure.ae_ae_eq_curry_of_prod (hAc.ae_le (Lp.coeFn_sub (V f) (V g)))
    rw [← hSub f g] at hV
    filter_upwards [traceToLp_ae hT.le (U (f-g)),traceToLp_ae hT.le (U f-U g),
      hRep (f-g),hRep f,hRep g,hV] with t hD hU h₀ h₁ h₂ h₃
    rw [hD,hU]
    change traceExtension hT.le (U (f-g)) t =
      traceExtension hT.le (U f) t-traceExtension hT.le (U g) t
    apply Lp.ext
    filter_upwards [h₀,h₁,h₂,h₃,
      Lp.coeFn_sub (traceExtension hT.le (U f) t) (traceExtension hT.le (U g) t)]
      with x h₀ h₁ h₂ h₃ h₄
    change traceExtension hT.le (U (f-g)) t x =
      (traceExtension hT.le (U f) t-traceExtension hT.le (U g) t) x
    rw [h₀,h₄]
    change V (f-g) (t,x) = traceExtension hT.le (U f) t x-traceExtension hT.le (U g) t x
    rw [h₁,h₂]
    exact h₃
  let A := AddMonoidHom.ofMapSub U hDiff
  let J := A.toRealLinearMap (AddMonoidHomClass.continuous_of_bound A K hBound)
  exact ⟨J,opNorm_le_bound _ hK hBound,hRep⟩

set_option maxHeartbeats 4300000 in
theorem acousticVectorTrace_norm_le (T : ℝ) :
    ‖acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro U
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖acousticVectorInsert (U t)‖ ≤ _
  exact ((acousticVectorInsert.le_of_opNorm_le acousticVectorInsert_norm_le _).trans_eq
    (one_mul _)).trans (U.norm_coe_le_norm t)

end ChaplyginBlowup.Acoustic
