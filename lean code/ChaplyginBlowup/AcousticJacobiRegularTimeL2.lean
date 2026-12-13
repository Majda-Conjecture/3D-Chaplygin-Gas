import ChaplyginBlowup.AcousticBesselRemainderL2
import ChaplyginBlowup.AcousticBesselQuantitativeL2
import ChaplyginBlowup.ComplexSlabCoefficient

/-! The explicit Bessel formula for the ordinary Jacobi source is an
actual L² time field. Its spatial slice is the distributional source
already appearing in the original weak equations. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal SchwartzMap

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

local notation "L²" => SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

private theorem memLp_continuousLinearMap_onSlab {T : ℝ} (L : L² →L[ℝ] L²)
    {F : ℝ → L²} (hF : MemLp F 2 (timeMeasure T)) :
    MemLp (fun t => L (F t)) 2 (timeMeasure T) :=
  L.lipschitz.comp_memLp L.map_zero hF

theorem memLp_scalarCoefficientL2_onSlab {T : ℝ} (a : ℝ → Space → ℂ)
    (ha : MemLp (Function.uncurry a) ⊤ ((timeMeasure T).prod (volume : Measure Space)))
    (hSlice : ∀ t : ℝ, MemLp (a t) ⊤ (volume : Measure Space))
    {U : ℝ → L²} (hU : MemLp U 2 (timeMeasure T)) :
    MemLp (fun t => scalarCoefficientL2 (hSlice t) (U t)) 2 (timeMeasure T) := by
  exact (memLp_slice_complexMultiplier lpNorm_nonneg (Function.uncurry a)
    ha.1 (ae_le_lpNorm_exponent_top ha) hSlice hU).1

variable {T : ℝ} (v : ℝ → Fin 3 → Space → ℂ)
  (hv : ∀ t j, boundedSobolevCoefficient 3 (v t j))
  (hV : ∀ (I : List (Fin 3)), I.length ≤ 3 → ∀ j,
    MemLp (fun z : ℝ × Space => spatialCoefficientJet I (v z.1 j) z.2)
      ⊤ ((timeMeasure T).prod (volume : Measure Space)))

include hV in
private theorem memLp_besselAdvectionProductL2_onSlab (I : List (Fin 3)) (hI : I.length ≤ 3)
    {G : ℝ → Fin 3 → L²} (hG : ∀ j, MemLp (fun t => G t j) 2 (timeMeasure T)) :
    MemLp (fun t => besselAdvectionProductL2 (v t) (hv t) I hI (G t)) 2 (timeMeasure T) := by
  unfold besselAdvectionProductL2
  exact memLp_finsetSum Finset.univ fun j _ => memLp_scalarCoefficientL2_onSlab
    (fun t => spatialCoefficientJet I (v t j)) (hV I hI j) (fun t => (hv t j I hI).2) (hG j)

include hV in
private theorem memLp_gradientBesselRemainderL2_onSlab
    {z r : ℝ → L²} {q : Fin 3 → ℝ → L²} (hz : MemLp z 2 (timeMeasure T))
    (hr : MemLp r 2 (timeMeasure T)) (hq : ∀ i, MemLp (q i) 2 (timeMeasure T)) (d : Fin 3) :
    MemLp (fun t => gradientBesselRemainderL2 (v t) (hv t) (z t) (r t) (fun j => q j t) d)
      2 (timeMeasure T) := by
  have hG (j : Fin 3) := memLp_continuousLinearMap_onSlab (besselGradientL2 j) hz
  have hH (i j : Fin 3) := memLp_continuousLinearMap_onSlab (besselHessianL2 j i) hz
  have hFirst (i : Fin 3) := memLp_besselAdvectionProductL2_onSlab v hv hV [i] (by simp) hG
  have hSecond (i : Fin 3) := memLp_besselAdvectionProductL2_onSlab v hv hV [i] (by simp) (hH i)
  have hThird (i : Fin 3) := memLp_besselAdvectionProductL2_onSlab v hv hV [i,i] (by simp) hG
  unfold gradientBesselRemainderL2
  dsimp only
  exact ((memLp_continuousLinearMap_onSlab besselL2 (hq d)).sub (hFirst d)).add
    (memLp_continuousLinearMap_onSlab (besselGradientL2 d) (hr.sub (memLp_finsetSum Finset.univ
      (fun i _ => ((hSecond i).const_smul (2:ℂ)).add (hThird i)))))

include hV in
private theorem memLp_divergenceBesselRemainderL2_onSlab
    {y : ℝ → L²} {q H : Fin 3 → ℝ → L²} (hy : MemLp y 2 (timeMeasure T))
    (hq : ∀ i, MemLp (q i) 2 (timeMeasure T)) (hH : ∀ i, MemLp (H i) 2 (timeMeasure T)) :
    MemLp (fun t => divergenceBesselRemainderL2 (v t) (hv t) (y t) (fun j => q j t) (fun j => H j t))
      2 (timeMeasure T) := by
  have hG (k j : Fin 3) := memLp_continuousLinearMap_onSlab (besselGradientL2 j) (hq k)
  have hB (i k j : Fin 3) := memLp_continuousLinearMap_onSlab (besselHessianL2 j i) (hq k)
  have hA (J : List (Fin 3)) (hJ : J.length ≤ 3) (i k : Fin 3) :=
    memLp_besselAdvectionProductL2_onSlab v hv hV J hJ (hB i k)
  have hC (J : List (Fin 3)) (hJ : J.length ≤ 3) (k : Fin 3) :=
    memLp_besselAdvectionProductL2_onSlab v hv hV J hJ (hG k)
  have hM₁ (i j : Fin 3) := memLp_scalarCoefficientL2_onSlab
    (fun t => spatialCoefficientJet [i] (v t j)) (hV [i] (by simp) j)
    (fun t => (hv t j [i] (by simp)).2) (hq i)
  have hM₂ (i j : Fin 3) := memLp_scalarCoefficientL2_onSlab
    (fun t => spatialCoefficientJet [i,j] (v t j)) (hV [i,j] (by simp) j)
    (fun t => (hv t j [i,j] (by simp)).2) (hq i)
  unfold divergenceBesselRemainderL2
  dsimp only
  apply MemLp.add
  · apply MemLp.sub
    · apply (memLp_continuousLinearMap_onSlab besselL2 hy).sub
      apply memLp_finsetSum
      intro i _
      apply memLp_finsetSum
      intro k _
      exact (((memLp_continuousLinearMap_onSlab (besselGradientL2 k) (hA [i] (by simp) i k)).sub
        (memLp_continuousLinearMap_onSlab besselL2 (hA [i,k] (by simp) i k))).const_smul (2:ℂ)).add
        ((memLp_continuousLinearMap_onSlab (besselGradientL2 k) (hC [i,i] (by simp) k)).sub
          (memLp_continuousLinearMap_onSlab besselL2 (hC [i,i,k] (by simp) k)))
    · apply memLp_finsetSum
      intro i _
      apply memLp_finsetSum
      intro j _
      exact (memLp_continuousLinearMap_onSlab (besselGradientL2 j) (hM₁ i j)).sub
        (memLp_continuousLinearMap_onSlab besselL2 (hM₂ i j))
  · exact memLp_finsetSum Finset.univ fun i _ =>
      memLp_continuousLinearMap_onSlab (besselGradientL2 i) (hH i)

set_option maxHeartbeats 9800000 in
private theorem norm_timeL2_jacobiSource_of_slices {T K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (w z r y F : TimeL2 T L²) (q H : Fin 3 → TimeL2 T L²)
    (h : ∀ᵐ t ∂timeMeasure T, ‖w t‖ ≤ ‖F t‖+L*((3+90*K)*‖z t‖+3*‖r t‖+‖y t‖+
      (2+60*K)*(∑ j,‖q j t‖)+∑ j,‖H j t‖)) :
    ‖w‖ ≤ ‖F‖+L*((3+90*K)*‖z‖+3*‖r‖+‖y‖+(2+60*K)*(∑ j,‖q j‖)+∑ j,‖H j‖) := by
  let τ := timeMeasure T
  let N (U : TimeL2 T L²) : TimeL2 T ℝ := (Lp.memLp U).norm.toLp _
  have hN (U : TimeL2 T L²) : ‖N U‖ = ‖U‖ := by
    dsimp only [N]
    rw [Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]
  have hNa (U : TimeL2 T L²) : ∀ᵐ t ∂τ, N U t = ‖U t‖ := (Lp.memLp U).norm.coeFn_toLp
  have hadd {U V : TimeL2 T ℝ} {a b : ℝ → ℝ}
      (ha : ∀ᵐ t ∂τ, U t = a t) (hb : ∀ᵐ t ∂τ, V t = b t) :
      ∀ᵐ t ∂τ, (U+V : TimeL2 T ℝ) t = a t+b t := by
    filter_upwards [ha,hb,Lp.coeFn_add U V] with t ht ht' hUV
    simpa only [Pi.add_apply,ht,ht'] using hUV
  have hscale (c : ℝ) {U : TimeL2 T ℝ} {a : ℝ → ℝ}
      (ha : ∀ᵐ t ∂τ, U t = a t) : ∀ᵐ t ∂τ, (c • U : TimeL2 T ℝ) t = c*a t := by
    filter_upwards [ha,Lp.coeFn_smul c U] with t ht hc
    simpa only [Pi.smul_apply,smul_eq_mul,ht] using hc
  let J (a : Fin 3 → TimeL2 T L²) : TimeL2 T ℝ := ∑ j, N (a j)
  have hJa (a : Fin 3 → TimeL2 T L²) : ∀ᵐ t ∂τ, J a t = ∑ j, ‖a j t‖ := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => N (a j)),
      ae_all_iff.mpr (fun j : Fin 3 => hNa (a j))] with t ht hit
    exact ht.trans (Finset.sum_congr rfl fun j _ => hit j)
  have hJn (a : Fin 3 → TimeL2 T L²) : ‖J a‖ ≤ ∑ j, ‖a j‖ := by
    simpa only [hN] using norm_sum_le Finset.univ (fun j => N (a j))
  let S := (3+90*K) • N z+(3:ℝ) • N r+N y+(2+60*K) • J q+J H
  let R := N F+L • S
  have hSa : ∀ᵐ t ∂τ, S t = (3+90*K)*‖z t‖+3*‖r t‖+‖y t‖+
      (2+60*K)*(∑ j,‖q j t‖)+∑ j,‖H j t‖ :=
    hadd (hadd (hadd (hadd (hscale _ (hNa z)) (hscale _ (hNa r))) (hNa y))
      (hscale _ (hJa q))) (hJa H)
  have hRa : ∀ᵐ t ∂τ, R t = ‖F t‖+L*((3+90*K)*‖z t‖+3*‖r t‖+‖y t‖+
      (2+60*K)*(∑ j,‖q j t‖)+∑ j,‖H j t‖) :=
    hadd (hNa F) (hscale L hSa)
  have hWR : ‖w‖ ≤ ‖R‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hRa,h] with t ht hwt
    rw [ht,Real.norm_of_nonneg (le_trans (norm_nonneg _) hwt)]
    exact hwt
  have hS : ‖S‖ ≤ (3+90*K)*‖z‖+3*‖r‖+‖y‖+(2+60*K)*(∑ j,‖q j‖)+∑ j,‖H j‖ := by
    unfold S
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) (hJn H))
      |>.trans ?_
    simp only [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 3+90*K),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2+60*K),hN]
    gcongr <;> exact hJn q
  refine hWR.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg hL,hN]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hS hL) _

include hv hV in
theorem exists_weightedJacobiRegularSource_timeL2
    (C DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ)
    (hCs : ∀ t i j, boundedSobolevCoefficient 0 (C t i j))
    (hDCs : ∀ t i j, boundedSobolevCoefficient 0 (DC t i j))
    (hgs : ∀ t i, boundedSobolevCoefficient 0 (g t i))
    (hDgs : ∀ t i, boundedSobolevCoefficient 0 (Dg t i)) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    (∀ i j, MemLp (Function.uncurry (fun t => C t i j)) ⊤ μ) →
    (∀ i j, MemLp (Function.uncurry (fun t => DC t i j)) ⊤ μ) →
    (∀ i, MemLp (Function.uncurry (fun t => g t i)) ⊤ μ) →
    (∀ i, MemLp (Function.uncurry (fun t => Dg t i)) ⊤ μ) →
    ∀ (z r y : TimeL2 T L²) (q F H : Fin 3 → TimeL2 T L²),
    ∃ G : Fin 3 → TimeL2 T L²,
      (∀ i, ∀ᵐ t ∂timeMeasure T,
        D (G i t) = weightedJacobiRegularSource (v t) (C t) (DC t) (g t) (Dg t) (D (z t))
          (D (r t)) (D (y t)) (fun j => D (q j t)) (fun j => D (F j t)) (fun j => D (H j t)) i) ∧
      ∀ {K L : ℝ}, 0 ≤ K → 0 ≤ L →
        (∀ᵐ t ∂timeMeasure T, ∀ l : List (Fin 3), 1 ≤ l.length → l.length ≤ 3 → ∀ j,
          ∀ᵐ x ∂(volume : Measure Space), ‖spatialCoefficientJet l (v t j) x‖ ≤ K) →
        (∀ i j, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), ‖C t i j x‖ ≤ L ∧ ‖DC t i j x‖ ≤ L) →
        (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), ‖g t i x‖ ≤ L ∧ ‖Dg t i x‖ ≤ L) →
        ∀ i, ‖G i‖ ≤ ‖F i‖+L*((3+90*K)*‖z‖+3*‖r‖+‖y‖+(2+60*K)*(∑ j,‖q j‖)+∑ j,‖H j‖) := by
  intro μ hC hDC hg hDg z r y q F H
  let G (i : Fin 3) (t : ℝ) := weightedJacobiRegularSourceL2 (v t) (hv t)
    (hCs t) (hDCs t) (hgs t) (hDgs t) (z t) (r t) (y t) (fun j => q j t)
    (fun j => F j t) (fun j => H j t) i
  have hG (i : Fin 3) : MemLp (G i) 2 (timeMeasure T) := by
    have hX (j : Fin 3) := memLp_continuousLinearMap_onSlab (besselGradientL2 j) (Lp.memLp z)
    have hQ : MemLp (fun t => besselDivergenceL2 (fun j => q j t)) 2 (timeMeasure T) := by
      unfold besselDivergenceL2
      exact memLp_finsetSum Finset.univ fun j _ =>
        memLp_continuousLinearMap_onSlab (besselGradientL2 j) (Lp.memLp (q j))
    have hR := memLp_gradientBesselRemainderL2_onSlab v hv hV (Lp.memLp z) (Lp.memLp r) (fun j => Lp.memLp (q j))
    have hS := memLp_divergenceBesselRemainderL2_onSlab v hv hV (Lp.memLp y)
      (fun j => Lp.memLp (q j)) (fun j => Lp.memLp (H j))
    unfold G weightedJacobiRegularSourceL2
    refine ((Lp.memLp (F i)).sub (memLp_finsetSum Finset.univ fun j _ => ?_)).sub ?_
    · exact (memLp_scalarCoefficientL2_onSlab (fun t => DC t i j) (hDC i j)
        (fun t => (hDCs t i j [] (by decide)).2) (hX j)).add
        (memLp_scalarCoefficientL2_onSlab (fun t => C t i j) (hC i j)
          (fun t => (hCs t i j [] (by decide)).2) (hR j))
    · exact (memLp_scalarCoefficientL2_onSlab (fun t => Dg t i) (hDg i)
        (fun t => (hDgs t i [] (by decide)).2) hQ).add
        (memLp_scalarCoefficientL2_onSlab (fun t => g t i) (hg i)
          (fun t => (hgs t i [] (by decide)).2) hS)
  refine ⟨fun i => (hG i).toLp _,fun i => ((hG i).coeFn_toLp).mono ?_,?_⟩
  · intro t ht
    change (hG i).toLp (G i) t = G i t at ht
    rw [ht]
    exact weightedJacobiRegularSourceL2_toDist (v t) (hv t) (hCs t) (hDCs t) (hgs t) (hDgs t)
      (z t) (r t) (y t) (fun j => q j t) (fun j => F j t) (fun j => H j t) i
  · intro K L hK hL hVB hCB hgB i
    apply norm_timeL2_jacobiSource_of_slices hK hL _ z r y (F i) q H
    filter_upwards [(hG i).coeFn_toLp,hVB,ae_all_iff.mpr (hCB i),hgB i] with t ht hVt hCt hgt
    change (hG i).toLp (G i) t = G i t at ht
    rw [ht]
    exact norm_weightedJacobiRegularSourceL2_le (v t) (hv t) hK hL hVt (hCs t) (hDCs t)
      (hgs t) (hDgs t) (z t) (r t) (y t) (fun j => q j t) (fun j => F j t) (fun j => H j t)
      i hCt hgt


set_option maxHeartbeats 14000000 in
theorem exists_acousticMaterialRemainders_timeL2 {T : ℝ}
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 1 (v t j))
    (K : Fin 3 → Fin 3 → ℝ)
    (hK : ∀ i j, 0 ≤ K i j)
    (Z B : TimeL2 T L²) (Q J : Fin 3 → TimeL2 T L²) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let A (i j : Fin 3) (w : ℝ × Space) := partialCoeff (axis i) (v w.1 j) w.2
    (∀ i j, AEStronglyMeasurable (A i j) μ) →
    (∀ i j, ∀ᵐ w ∂μ, ‖A i j w‖ ≤ K i j) →
    ∃ (R : TimeL2 T L²) (H : Fin 3 → TimeL2 T L²),
      (∀ᵐ t ∂timeMeasure T, D (R t) = D (B t)-
        ∑ i, TemperedDistribution.smulLeftCLM ℂ (partialCoeff (axis i) (v t i)) (D (Z t))) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, D (H i t) = D (J i t)-
        ∑ j, TemperedDistribution.smulLeftCLM ℂ (partialCoeff (axis i) (v t j)) (D (Q j t))) ∧
      ‖R‖ ≤ ‖B‖+(∑ i, K i i)*‖Z‖ ∧
      ∀ i, ‖H i‖ ≤ ‖J i‖+∑ j, K i j*‖Q j‖ := by
  intro μ A hA hM
  have hExists (i j : Fin 3) :=
    exists_complexSlabMultiplier (hK i j) (A i j) (hA i j) (hM i j)
      (fun t => (hv t j [i] (by simp)).2)
  choose M hNorm hSlice using hExists
  let τ := timeMeasure T
  let R := B-∑ i, M i i Z
  let H (i : Fin 3) := J i-∑ j, M i j (Q j)
  have hCalc (i j : Fin 3) (U : TimeL2 T L²) : ∀ᵐ t ∂τ,
      D (M i j U t) = TemperedDistribution.smulLeftCLM ℂ (partialCoeff (axis i) (v t j)) (D (U t)) := by
    filter_upwards [hSlice i j U] with t ht
    rw [ht]
    exact scalarCoefficientL2_toDist (hv t j [i] (by simp)).1 (hv t j [i] (by simp)).2 (U t)
  have hBound (i j : Fin 3) (U : TimeL2 T L²) : ‖M i j U‖ ≤ K i j*‖U‖ :=
    (M i j).le_of_opNorm_le (hNorm i j) U
  refine ⟨R,H,?_,?_,?_,?_⟩
  · let P (i : Fin 3) := M i i Z
    filter_upwards [Lp.coeFn_sub B (∑ i, P i),Lp.coeFn_fun_finsetSum Finset.univ P,
      ae_all_iff.mpr (fun i => hCalc i i Z)] with t ht hs hC
    rw [show R t = B t-(∑ i, P i) t from ht,hs,map_sub,map_sum]
    exact congrArg (fun a => D (B t)-a) (Finset.sum_congr rfl fun i _ => hC i)
  · intro i
    let P (j : Fin 3) := M i j (Q j)
    filter_upwards [Lp.coeFn_sub (J i) (∑ j, P j),Lp.coeFn_fun_finsetSum Finset.univ P,
      ae_all_iff.mpr (fun j => hCalc i j (Q j))] with t ht hs hC
    rw [show H i t = J i t-(∑ j, P j) t from ht,hs,map_sub,map_sum]
    exact congrArg (fun a => D (J i t)-a) (Finset.sum_congr rfl fun j _ => hC j)
  · change ‖B-∑ i, M i i Z‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hBound i i Z)
  · intro i
    change ‖J i-∑ j, M i j (Q j)‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => hBound i j (Q j))) _)

end ChaplyginBlowup.Sobolev
