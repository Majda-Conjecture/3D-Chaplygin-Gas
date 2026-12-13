import ChaplyginBlowup.AcousticBesselDivergenceTime
import ChaplyginBlowup.AcousticBesselTimeBounds
import ChaplyginBlowup.AcousticMassRawLeibniz
import ChaplyginBlowup.FourierInputSpatialJets
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.SpatialWordTimeControl

/-! Bounds on the actual acoustic inputs to the ordinary Jacobi source,
from continuous Fourier traces and from lower-order estimates of the
same Bessel fields. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

set_option maxHeartbeats 6200000 in
theorem exists_timeL2_weakSpatialJets_of_weightedTrace {T : ℝ} (hT : 0 ≤ T) (m : ℕ)
    (U G : Trace T SpatialL2)
    (h : ∀ t : Icc (0:ℝ) T, IsWeightedTransform m (U t) (G t)) :
    ∃ F : List Space → TimeL2 T SpatialL2, F [] = traceToLp hT U ∧
      HasTimeL2SpatialWeakDerivativesTo m F ∧
      ∀ I : List (Fin 3), ‖F (I.map axis)‖ ≤ Real.sqrt T*‖G‖ := by
  have hLp : ∀ᵐ t ∂timeMeasure T,
      IsWeightedTransform m (traceToLp hT U t) (traceToLp hT G t) := by
    filter_upwards [traceToLp_ae hT U,traceToLp_ae hT G] with t hU hG
    rw [show traceToLp hT U t = traceExtension hT U t from hU,
      show traceToLp hT G t = traceExtension hT G t from hG]
    exact h (projIcc 0 T hT t)
  obtain ⟨F,hF₀,hF,hBound⟩ := exists_timeL2_weakSpatialJets_of_weightedTransform m
    (traceToLp hT U) (traceToLp hT G) hLp
  have hOp : ‖(traceToLp hT : Trace T SpatialL2 →L[ℝ] TimeL2 T SpatialL2)‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  exact ⟨F,hF₀,hF,fun I => (hBound I).trans ((traceToLp hT).le_of_opNorm_le hOp G)⟩

set_option maxHeartbeats 4200000 in
theorem exists_besselDivergence_timeL2_wordBound {T : ℝ} (m : ℕ)
    (Q : Fin 3 → List Space → TimeL2 T SpatialL2)
    (hQ : ∀ i, HasTimeL2SpatialWeakDerivativesTo m (Q i)) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselDivergenceL2 (fun i => Q i [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+1) V ∧
      ∀ I : List (Fin 3), I.length ≤ m+1 →
        ‖V (I.map axis)‖ ≤ 3*∑ i, ‖Q i ((I.drop (I.length-m)).map axis)‖ := by
  choose Z hZ₀ hZ hBound using fun i => exists_besselGradient_timeL2_wordBound m i (Q i) (hQ i)
  let V (l : List Space) := ∑ i,Z i l
  have hBase (i : Fin 3) : ∀ᵐ t ∂timeMeasure T,
      Z i [] t = besselGradientL2 i (Q i [] t) := by
    rw [hZ₀ i]
    exact (besselGradientL2 i).coeFn_compLpL _
  refine ⟨V,?_,HasTimeL2SpatialWeakDerivativesTo.finsetSum univ Z (fun i _ => hZ i),?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i => Z i []),ae_all_iff.mpr hBase]
      with t hSum hPoint
    change V [] t = ∑ i,Z i [] t at hSum
    rw [hSum,besselDivergenceL2]
    exact sum_congr rfl (fun i _ => hPoint i)
  · intro I hI
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (hBound i I hI).trans
      (mul_le_mul_of_nonneg_right (besselGradient_coordinate_bound_le_three i) (norm_nonneg _)))

set_option maxHeartbeats 2100000 in
theorem timeSpatialWordControl_eq_of_same_base {T : ℝ} {m b : ℕ} (hb : b ≤ m)
    {U V : List Space → TimeL2 T SpatialL2}
    (hU : HasTimeL2SpatialWeakDerivativesTo m U) (hV : HasTimeL2SpatialWeakDerivativesTo b V)
    (h₀ : ∀ᵐ t ∂timeMeasure T, U [] t = V [] t) :
    timeSpatialWordControl U b = timeSpatialWordControl V b := by
  apply timeSpatialWordControl_congr
  exact fun l hl => hU.eq_of_base hV (Lp.ext h₀) l (hl.trans hb) hl

set_option maxHeartbeats 5200000 in
/-- The Cauchy and Leibniz estimates both use these representatives of
the physical coefficient derivatives. The same jet has both bounds. -/
theorem exists_smoothCoefficient_weakWords_with_bounds
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {f : Space → K} (hf : ContDiff ℝ ∞ f) {b m : ℕ} (hb : b ≤ m)
    {L H : ℝ}
    (hMem : ∀ I : List (Fin 3), I.length ≤ m →
      MemLp (orderedDerivative (I.map axis) f) 2 (volume : Measure Space))
    (hLow : ∀ I : List (Fin 3), I.length ≤ b →
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ L)
    (hHigh : ∀ I : List (Fin 3), I.length ≤ m →
      lpNorm (orderedDerivative (I.map axis) f) 2 volume ≤ H) :
    ∃ U : List Space → HilbertSpatialL2 K,
      (∀ l : List Space, l.length ≤ m → (U l : Space → K) =ᵐ[volume] orderedDerivative l f) ∧
      HasSpatialWeakDerivativesTo m U ∧
      (∀ k ≤ b, spatialWordMaximum U k ≤ L) ∧
      (∀ k ≤ m, spatialWordMaximum U k ≤ H) := by
  obtain ⟨U,hRep,hWeak⟩ := exists_smoothSpatialL2Jets hf m hMem
  have hNorm (I : List (Fin 3)) (hI : I.length ≤ m) :
      ‖U (I.map axis)‖ = lpNorm (orderedDerivative (I.map axis) f) 2 volume := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hRep _ (by simpa only [List.length_map] using hI)),
      toReal_eLpNorm (hMem I hI).1]
  refine ⟨U,hRep,fun l e hl => hWeak l hl e,?_,?_⟩
  · intro k hk
    unfold spatialWordMaximum
    apply Finset.sup'_le
    intro I _
    have hI : (List.ofFn I).length ≤ b := by simpa only [List.length_ofFn] using hk
    rw [hNorm _ (hI.trans hb)]
    exact hLow _ hI
  · intro k hk
    unfold spatialWordMaximum
    apply Finset.sup'_le
    intro I _
    have hI : (List.ofFn I).length ≤ m := by simpa only [List.length_ofFn] using hk
    rw [hNorm _ hI]
    exact hHigh _ hI

end ChaplyginBlowup.Sobolev
