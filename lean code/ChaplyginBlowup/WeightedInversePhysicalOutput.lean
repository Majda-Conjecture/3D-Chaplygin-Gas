import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.WeightedInverseOrderBudget

/-! Read out the physical inverse and sum its order recurrence. The
velocity is u plus the potential velocity, and the scalar is σ. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 11000000 in
theorem norm_combinedPhysicalSobolevTrace_le {T : ℝ} (n : ℕ)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace) :
    let E := acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)
    let Z (l : List Space) := W l+E (U l)
    ‖spatialSobolevTraceSize Z n‖ ≤ 2*‖coupledSobolevTraceSize n U W‖ := by
  intro E Z
  let C := coupledSobolevTraceSize n U W
  have hC : 0 ≤ 2*‖C‖ := by positivity
  apply (ContinuousMap.norm_le _ hC).mpr
  intro t
  let L (j : ℕ) := ∑ i : Fin j → Fin 3, ‖U ((List.ofFn i).map axis) t‖^2
  let M (j : ℕ) := ∑ i : Fin j → Fin 3, ‖W ((List.ofFn i).map axis) t‖^2
  let N (j : ℕ) := ∑ i : Fin j → Fin 3, ‖Z ((List.ofFn i).map axis) t‖^2
  have hEnergy (j : ℕ) : N j ≤ 2*L j+2*M j := by
    calc
      _ ≤ ∑ i : Fin j → Fin 3, (2*‖U ((List.ofFn i).map axis) t‖^2+
          2*‖W ((List.ofFn i).map axis) t‖^2) := by
        apply sum_le_sum
        intro i _
        let l := (List.ofFn i).map axis
        have h := acousticVectorInsert.le_of_opNorm_le acousticVectorInsert_norm_le (U l t)
        have hZ : ‖Z l t‖ ≤ ‖W l t‖+‖U l t‖ := by
          change ‖W l t+acousticVectorInsert (U l t)‖ ≤ _
          exact (norm_add_le _ _).trans (add_le_add le_rfl (h.trans_eq (one_mul _)))
        exact (pow_le_pow_left₀ (norm_nonneg _) hZ 2).trans
          (by nlinarith only [sq_nonneg (‖U l t‖-‖W l t‖)])
      _ = _ := by simp only [L,M,sum_add_distrib,Finset.mul_sum]
  have hCL : ‖C t‖^2 = (∑ j ∈ range (n+1), (n.choose j:ℝ)*L j)+
      (∑ j ∈ range (n+1), (n.choose j:ℝ)*M j) := by
    change ‖Real.sqrt ((Real.sqrt (∑ j ∈ range (n+1), (n.choose j:ℝ)*L j))^2+
       (Real.sqrt (∑ j ∈ range (n+1), (n.choose j:ℝ)*M j))^2)‖^2 = _
    have hL : 0 ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ)*L j :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have hM : 0 ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ)*M j :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hL,Real.sq_sqrt hM,
      Real.sq_sqrt (add_nonneg hL hM)]
  change ‖Real.sqrt (∑ j ∈ range (n+1), (n.choose j:ℝ)*N j)‖ ≤ 2*‖C‖
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_left hC).mpr
  calc
    _ ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ)*(2*L j+2*M j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hEnergy j) (Nat.cast_nonneg _)
    _ = ∑ j ∈ range (n+1), (2*((n.choose j:ℝ)*L j)+2*((n.choose j:ℝ)*M j)) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = 2*‖C t‖^2 := by
      rw [hCL]
      simp only [sum_add_distrib,← Finset.mul_sum]
      ring
    _ ≤ 2*‖C‖^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (C.norm_coe_le_norm t) 2) (by norm_num)
    _ ≤ (2*‖C‖)^2 := by nlinarith only [sq_nonneg ‖C‖]

set_option maxHeartbeats 13000000 in
/-- Sum the physical recurrence (3.74) and reconstruct the weighted
pair, retaining its scalar initial trace. -/
theorem exists_weightedInversePhysicalOutput_of_recursion
    {T P : ℝ} (hT : 0 < T) (hP : 2 ≤ P) {b m : ℕ} (hbm : b ≤ m) (aBase aStep : ℕ)
    (J : List Space → TimeL2 T EnergySpace) (G : List Space → Trace T EnergySpace)
    (γ : SpaceTime → ℝ) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E₀ : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (R Ξ : List Space → spaceFirstL2 T)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) :
    let r := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂timeMeasure T
    let F := weightedInverseSourceSobolevNorm J
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E₀
    let V (j : ℕ) := weightedInversePhysicalSobolevNorm j r U W R Ξ
    V b ≤ P^aBase*F b →
    (∀ j, b ≤ j → j < m →
      V (j+1) ≤ P^(aStep*(j+2))*Real.exp ((aStep:ℝ)*((j:ℝ)+2)^4)*
        (F (j+1)+V j+B (j+1)*F b)) →
    let a := max aBase aStep
    let d := a+2
    ∃ Z : List Space → Trace T EnergySpace,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space),
        Z [] t x = W [] t x+energyPairMap (0,U [] t x)) ∧
      acousticScalarL2 (Z [] (leftEndpoint hT.le)) = acousticScalarL2 (W [] (leftEndpoint hT.le)) ∧
      ‖spatialSobolevTraceSize Z m‖ ≤ P^(d*(m+1)^2)*Real.exp ((d:ℝ)*((m:ℝ)+1)^5)*(F m+B m*F b) := by
  intro r F B V hBase hStep a d
  have hP₁ := one_le_two.trans hP
  have hF (j : ℕ) : 0 ≤ F j := weightedInverseSourceSobolevNorm_nonneg J _
  have hB (j : ℕ) : 0 ≤ B j := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hBase' : V b ≤ P^a*F b := hBase.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hP₁ (le_max_left aBase aStep)) (hF b))
  have hRec (j : ℕ) (hbj : b ≤ j) (hjm : j < m) :
      V (j+1) ≤ (P^(a*(j+2))*Real.exp ((a:ℝ)*((j:ℝ)+2)^4))*
        (V j+F (j+1)+B (j+1)*F b) := by
    have hCost : P^(aStep*(j+2))*Real.exp ((aStep:ℝ)*((j:ℝ)+2)^4) ≤
        P^(a*(j+2))*Real.exp ((a:ℝ)*((j:ℝ)+2)^4) := by
      apply mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ (le_max_right aBase aStep)))
        _ (Real.exp_pos _).le (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show aStep ≤ a from le_max_right aBase aStep)) (by positivity))
    have hRhs : 0 ≤ F (j+1)+V j+B (j+1)*F b := add_nonneg
      (add_nonneg (hF _) (weightedInversePhysicalSobolevNorm_nonneg hT.le j U W R Ξ))
      (mul_nonneg (hB _) (hF _))
    simpa only [add_comm (F (j+1)) (V j)] using
      (hStep j hbj hjm).trans (mul_le_mul_of_nonneg_right hCost hRhs)
  have hBound := weightedInverse_orderBudget hbm hP V F B hF hB
    (weightedInverseSourceSobolevNorm_monotone J) (weightedInverseBackgroundSobolevNorm_monotone G Γ E₀) hBase' hRec
  let E := acousticVectorInsert.compLeftContinuous ℝ (Icc (0:ℝ) T)
  let Z (l : List Space) := W l+E (U l)
  have hZ (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun l => Z l t) := by
    intro l e hl
    exact (hW t l e hl).add ((hU t l e hl).compLpL (energyPairMap.comp (inr ℝ ℝ Space)))
  have hNorm : ‖spatialSobolevTraceSize Z m‖ ≤ 2*V m := by
    refine (norm_combinedPhysicalSobolevTrace_le m U W).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    dsimp only [V,weightedInversePhysicalSobolevNorm]
    exact (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (labelTimeSobolevNorm_nonneg _ _)))
  refine ⟨Z,hZ,?_,?_,?_⟩
  · intro t
    filter_upwards [Lp.coeFn_add (W [] t) (acousticVectorInsert (U [] t)),
      acousticVectorInsert_ae (U [] t)] with x hx he
    change (W [] t+acousticVectorInsert (U [] t)) x = _
    rw [hx]
    change W [] t x+acousticVectorInsert (U [] t) x = _
    rw [he]
  · change acousticScalarL2 (W [] (leftEndpoint hT.le)+acousticVectorInsert (U [] (leftEndpoint hT.le))) = _
    rw [map_add,show acousticScalarL2 (acousticVectorInsert (U [] (leftEndpoint hT.le))) = (0:ScalarL2) by
      simpa only [map_zero,zero_add] using acousticScalarL2_insert 0 (U [] (leftEndpoint hT.le)),add_zero]
  · refine hNorm.trans ((mul_le_mul_of_nonneg_left hBound (by norm_num)).trans ?_)
    let x := (m:ℝ)+1
    have hX : 0 ≤ F m+B m*F b := add_nonneg (hF m) (mul_nonneg (hB m) (hF b))
    have hPow : (a+1)*(m+1)^2+1 ≤ d*(m+1)^2 := by
      have h₁ : 1 ≤ (m+1)^2 := by
        simpa only [one_pow] using pow_le_pow_left' (show 1 ≤ m+1 by omega) 2
      calc
        _ ≤ (a+1)*(m+1)^2+(m+1)^2 := Nat.add_le_add_left h₁ _
        _ = _ := by dsimp only [d]; ring
    have hExp : Real.exp ((a:ℝ)*x^5) ≤ Real.exp ((d:ℝ)*x^5) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show a ≤ d by dsimp only [d]; omega)) (by positivity))
    calc
      _ ≤ (P*P^((a+1)*(m+1)^2))*Real.exp ((a:ℝ)*x^5)*(F m+B m*F b) := by
        have hCoeff : 0 ≤ P^((a+1)*(m+1)^2)*Real.exp ((a:ℝ)*x^5)*(F m+B m*F b) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hX
        have h := mul_le_mul_of_nonneg_right hP hCoeff
        exact h.trans_eq (by ring)
      _ = P^((a+1)*(m+1)^2+1)*Real.exp ((a:ℝ)*x^5)*(F m+B m*F b) := by
        rw [pow_succ' P ((a+1)*(m+1)^2)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hP₁ hPow) hExp
        (Real.exp_pos _).le (by positivity)) hX

end ChaplyginBlowup.Acoustic
