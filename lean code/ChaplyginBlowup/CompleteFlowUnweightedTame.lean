import ChaplyginBlowup.CompleteFlowTameBound
import ChaplyginBlowup.CompleteFlowOrderCost

/-! Use the complete flow estimate in the physical unweighted Sobolev
norm. Its constant depends on the fixed geometric controls. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 14500000 in
theorem completeFlow_unweightedDisplacement_le_one_high_norm_cubicLog {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K L P : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P)
    (a : ℕ) (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {Z : Space → Trace T Space}
    (hZ : ContDiff ℝ ∞ Z)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hZX : ∀ x (t : Icc (0:ℝ) T), Z x t = X (t,x))
    (hEq : ∀ x, Z x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT.le (A.superposition (Z x)))
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (A.field t : Space → Space) x‖ ≤ L)
    {r : ℕ} (hr : 2 ≤ r) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hVelocity : ∀ j ≤ r, ∀ t : Icc (0:ℝ) T, MemLp (iteratedFDeriv ℝ j (A.field t : Space → Space))
        2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (A.field t : Space → Space)) 2 volume ≤ M j) :
    let b (u : ℝ) := A.field (projIcc 0 T hT.le u)
    let D (u : ℝ) := ∑ k : Fin r, lpNorm (iteratedFDeriv ℝ (k.val+1) (b u : Space → Space)) 2 volume
    let F := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    ∀ (j : Fin r) (s t : Icc (0:ℝ) T),
      let Y := iteratedFDeriv ℝ (j.val+1) (fun x => X (t,V s x)-x)
      MemLp Y 2 (volume : Measure Space) ∧ lpNorm Y 2 volume ≤
        P^((6*a+3)*(r+1))*Real.exp ((8+Real.log F)*(((r:ℝ)+1)^3*max 1 (Real.log ((r:ℝ)+2))))*(∫ u in Icc 0 T, D u) := by
  intro b D F j s t Y
  have hWeight : densityMeasure (fun x : Space => (conjugatingWeight 0 1 x)^2) =
      (volume : Measure Space) := by
    have hOne : (fun x : Space => (conjugatingWeight 0 1 x)^2) = fun _ => (1:ℝ) := by
      funext x
      simp [conjugatingWeight]
    rw [hOne]
    simp [densityMeasure]
  have h := completeFlow_weightedDisplacement_le_one_high_norm hT hO hU hX hv hMap hFlow
    hInv hSlab hK hF hG A hZ hAX hZX hEq V hV hXV hVX
    (a := 0) (R := 1) le_rfl zero_lt_one hL hLow hr M hM
    (by simpa only [hWeight] using hVelocity) j s t
  have hCost := completeFlow_unweighted_orderCost_cubicLog hT.le hK hL hP a r hTa hKa hLa
  dsimp only at h hCost
  have hD : 0 ≤ ∫ u in Icc 0 T, D u :=
    integral_nonneg fun u => sum_nonneg fun k _ => lpNorm_nonneg
  refine ⟨by simpa only [hWeight,Y] using h.1,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hCost hD)
  have hMatrixOrder :
      (max 1 ‖spatialMatrixAction‖*(3:ℝ)^(r-1))*max 1 ‖spatialOperatorEntries‖ =
        (max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖)*(3:ℝ)^(r-1) :=
    mul_right_comm _ _ _
  simpa only [Y,b,D,hWeight,mul_zero,zero_mul,Real.rpow_zero,one_mul,abs_zero,zero_div,add_zero,
    Real.sqrt_eq_rpow,hMatrixOrder] using h.2

set_option maxHeartbeats 14500000 in
theorem completeFlow_unweightedDisplacement_le_one_high_norm {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    {K L P : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P)
    (a : ℕ) (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {Z : Space → Trace T Space}
    (hZ : ContDiff ℝ ∞ Z)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hZX : ∀ x (t : Icc (0:ℝ) T), Z x t = X (t,x))
    (hEq : ∀ x, Z x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT.le (A.superposition (Z x)))
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (A.field t : Space → Space) x‖ ≤ L)
    {r : ℕ} (hr : 2 ≤ r) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hVelocity : ∀ j ≤ r, ∀ t : Icc (0:ℝ) T, MemLp (iteratedFDeriv ℝ j (A.field t : Space → Space))
        2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (A.field t : Space → Space)) 2 volume ≤ M j) :
    let b (u : ℝ) := A.field (projIcc 0 T hT.le u)
    let D (u : ℝ) := ∑ k : Fin r, lpNorm (iteratedFDeriv ℝ (k.val+1) (b u : Space → Space)) 2 volume
    let F := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    ∀ (j : Fin r) (s t : Icc (0:ℝ) T),
      let Y := iteratedFDeriv ℝ (j.val+1) (fun x => X (t,V s x)-x)
      MemLp Y 2 (volume : Measure Space) ∧ lpNorm Y 2 volume ≤
        P^((6*a+3)*(r+1))*Real.exp ((8+Real.log F)*((r:ℝ)+1)^4)*(∫ u in Icc 0 T, D u) := by
  intro b D F j s t Y
  obtain ⟨hm,hn⟩ := completeFlow_unweightedDisplacement_le_one_high_norm_cubicLog hT hO hU hX hv
    hMap hFlow hInv hSlab hK hL hP a hTa hKa hLa hF hG A hZ hAX hZX hEq V hV hXV hVX hLow hr M hM hVelocity j s t
  have hD : 0 ≤ ∫ u in Icc 0 T, D u := integral_nonneg fun _ => sum_nonneg fun _ _ => lpNorm_nonneg
  have hF₁ : 1 ≤ F := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  exact ⟨hm,hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (flowLogCubic_le_fourth r)
      (add_nonneg (by norm_num) (Real.log_nonneg hF₁)))) (pow_nonneg (zero_le_two.trans hP) _)) hD)⟩

end ChaplyginBlowup.Acoustic
