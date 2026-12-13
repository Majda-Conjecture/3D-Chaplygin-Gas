import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.FiniteFlowJetSobolev

/-! Change of spatial measure for the same two-time particle flow on its
closed interval, using only the actual spatial differential and speed. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped BigOperators ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

/-- Change of spatial measure for the actual two-time flow. Only the
first derivative and the physical velocity are needed for this step. -/
theorem completeFlow_measure_of_closedRates {T : ℝ} (hT : 0 ≤ T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (hSlice : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => X (t,x)))
    {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (hVel : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ M)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x)
    (hVX : ∀ (s : Icc (0:ℝ) T) x, V s (X (s,x)) = x)
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    let I := Icc (0:ℝ) T
    let Y (s t : I) (x : Space) := X (t,V s x)
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let C := (1+M*T/R)^(2*a)*(6*K^6)
    0 ≤ C ∧ ∀ (s t : I),
      ContDiff ℝ ∞ (Y s t) ∧ μ.map (Y s t) ≤ ENNReal.ofReal C • μ ∧
        ∀ x, ‖fderiv ℝ (Y s t) x‖ ≤ K^2 := by
  intro I Y μ C
  let X₀ (t : I) (x : Space) := X (t,x)
  have hKX (t : I) (x : Space) : ‖fderiv ℝ (X₀ t) x‖ ≤ K :=
    hF (t,x) ⟨t.property,mem_univ x⟩
  have hKV (t : I) (x : Space) : ‖fderiv ℝ (V t) x‖ ≤ K := by
    have hx : ((t:ℝ),V t x) ∈ I ×ˢ (univ : Set Space) := ⟨t.property,mem_univ _⟩
    rw [fderiv_flowStartingInverse (X := X) (V := V t) (s := (t:ℝ))
      ((hSlice t).differentiable (by simp)) ((hV t).differentiable (by simp)) (hXV t) x (hFlow.jacobian_isUnit t (V t x))]
    exact hG _ hx
  have hTravel (s t : I) (x : Space) : ‖X (s,V t x)-x‖ ≤ M*T := by
    have hCurve (u : ℝ) (hu : u ∈ I) :
        HasDerivWithinAt (fun q => X (q,V t x)) (v (u,X (u,V t x))) I u :=
      hFlow.path_rate ⟨u,hu⟩ (V t x)
    have hDist : ‖(s:ℝ)-(t:ℝ)‖ ≤ T := by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith only [s.property.1,t.property.2],by linarith only [s.property.2,t.property.1]⟩
    have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hCurve
      (fun u hu => hVel ⟨u,hu⟩ (X (u,V t x))) (convex_Icc (0:ℝ) T) t.property s.property
    change ‖X (s,V t x)-X (t,V t x)‖ ≤ M*‖(s:ℝ)-(t:ℝ)‖ at hLip
    rw [hXV] at hLip
    exact hLip.trans (mul_le_mul_of_nonneg_left hDist hM)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨hC,fun s t => ⟨(hSlice t).comp (hV s),?_,?_⟩⟩
  · change μ.map (X₀ t ∘ V s) ≤ ENNReal.ofReal C • μ
    exact map_conjugatingWeight_le_completeFlow X₀ V
      (fun t => contDiff_infty.mp (hSlice t) 1) (fun t => contDiff_infty.mp (hV t) 1)
      hXV hVX hK hKX hKV s t ha hR (hTravel s t)
  · intro x
    change ‖fderiv ℝ (X₀ t ∘ V s) x‖ ≤ K^2
    rw [fderiv_comp x ((hSlice t).differentiable (by simp) (V s x))
      ((hV s).differentiable (by simp) x),pow_two]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hKX t _) (hKV s x) (norm_nonneg _) (zero_le_one.trans hK))

end ChaplyginBlowup.Acoustic
