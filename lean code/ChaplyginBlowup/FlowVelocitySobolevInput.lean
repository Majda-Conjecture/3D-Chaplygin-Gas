import ChaplyginBlowup.CompleteFlowOrderCost
import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import Mathlib.MeasureTheory.Integral.Prod

/-! The time integral in the complete-flow estimate is controlled by
the velocity component of the original physical background. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev EulerContinuousTimeIntegral

/-- The spatial derivative has the operator norm. Taking its real squared
norm first gives a measurable scalar time integral. -/
theorem integrable_weighted_velocityJet_norm {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) (μ : Measure Space) [SFinite μ] [IsSeparable μ]
    (n : ℕ) {B : ℝ}
    (hV : ∀ t : Icc (0:ℝ) T, MemLp (iteratedFDeriv ℝ n (A.field t : Space → Space)) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ n (A.field t : Space → Space)) 2 μ ≤ B) :
    IntegrableOn (fun t : ℝ => lpNorm
      (iteratedFDeriv ℝ n (A.field (projIcc 0 T hT t) : Space → Space)) 2 μ) (Icc 0 T) := by
  let S (z : SpaceTime) : ℝ := ‖A.jet n (projIcc 0 T hT z.1) z.2‖^2
  have hS : Continuous S := by dsimp only [S]; fun_prop
  have hInt := hS.stronglyMeasurable.integral_prod_right' (ν := μ)
  have hNorm (t : ℝ) :
      lpNorm (iteratedFDeriv ℝ n (A.field (projIcc 0 T hT t) : Space → Space)) 2 μ =
        Real.sqrt (∫ x, S (t,x) ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hV (projIcc 0 T hT t)).1.1,Real.sqrt_eq_rpow]
    simp only [S,A.jet_eq,ENNReal.toReal_ofNat,Real.rpow_two,one_div]
  have hMeas := (Real.continuous_sqrt.measurable.comp hInt.measurable).aestronglyMeasurable
      (μ := (volume : Measure ℝ).restrict (Icc 0 T))
  have hConst : IntegrableOn (fun _ : ℝ => B) (Icc (0:ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  apply hConst.mono'
  · exact hMeas.congr (.of_forall fun t => (hNorm t).symm)
  · exact .of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg]
      exact (hV (projIcc 0 T hT t)).2

/-- Control the actual time integral of all positive spatial derivative
orders through m+1 with one occurrence of the physical background norm. -/
theorem completeFlow_velocityJet_integral_of_background
    {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {v : SpaceTime → Space} {c γ : SpaceTime → ℝ}
    (hA : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), Γ [] t x = γ (t,x))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) :
    let N := (3:ℝ)^(m+1)*weightedInverseBackgroundSobolevNorm m G Γ E
    let D (u : ℝ) := ∑ k : Fin (m+1), lpNorm
      (iteratedFDeriv ℝ (k.val+1) (A.field (projIcc 0 T hT u) : Space → Space)) 2 volume
    (∀ j ≤ m+1, ∀ t : Icc (0:ℝ) T, MemLp (iteratedFDeriv ℝ j (A.field t : Space → Space))
      2 (volume : Measure Space) ∧ lpNorm (iteratedFDeriv ℝ j (A.field t : Space → Space)) 2 volume ≤ N) ∧
    IntegrableOn D (Icc 0 T) ∧ (∫ u in Icc 0 T, D u) ≤ T*((m+1:ℕ):ℝ)*N := by
  intro N D
  have hFun (t : Icc (0:ℝ) T) : (A.field t : Space → Space) = fun x => v (t,x) := funext (hA t)
  obtain ⟨_,hPhysical⟩ := pressureBackground_derivative_norms_of_SobolevTrace m G Γ E
    hG hΓ hG₀ hΓ₀ (fun t => (hFun t) ▸ A.smooth t) hc hγ
  have hDerivative (j : ℕ) (hj : j ≤ m+1) (t : Icc (0:ℝ) T) :
      MemLp (iteratedFDeriv ℝ j (A.field t : Space → Space)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (A.field t : Space → Space)) 2 volume ≤ N := by
    rw [hFun t]
    exact (hPhysical t).1 j hj
  have hInt : IntegrableOn D (Icc 0 T) :=
    integrable_finsetSum _ (fun i _ => integrable_weighted_velocityJet_norm hT A volume
      (i.val+1) (hDerivative _ i.isLt))
  have hBound (t : ℝ) : D t ≤ ((m+1:ℕ):ℝ)*N := calc
    _ ≤ ∑ _i : Fin (m+1), N := sum_le_sum fun i _ => (hDerivative (i.val+1) i.isLt _).2
    _ = _ := by simp
  refine ⟨hDerivative,hInt,?_⟩
  calc
    _ ≤ ∫ _u in Icc (0:ℝ) T, ((m+1:ℕ):ℝ)*N :=
      integral_mono_ae hInt (integrableOn_const isCompact_Icc.measure_ne_top) (.of_forall hBound)
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le hT,sub_zero,smul_eq_mul,mul_assoc]


set_option maxHeartbeats 2500000 in
/-- Absorb the single derivative lost on passing to the Jacobi matrix
in the fourth-power order constant of (3.74), uniformly in the order. -/
theorem completeFlow_physicalBackground_orderCost_of_envelope (a : ℕ)
    (θ : ℕ → ℝ) (hθ : ∀ j, 0 ≤ θ j) (hStep : ∀ j, θ (j+1) ≤ 16*θ j) :
    ∃ d : ℕ, ∀ {P T B : ℝ}, 2 ≤ P → 0 ≤ T → 1+T ≤ P^a → 0 ≤ B → ∀ m : ℕ,
      let S := max 1 ‖spatialOperatorEntries‖
      let D := max 1 ‖spatialMatrixAction‖*S
      let C := P^((6*a+3)*(m+2))*Real.exp ((8+Real.log D)*(θ (m+1)))
      S*(C*(T*((m+1:ℕ):ℝ)*((3:ℝ)^(m+1)*B))) ≤
        P^(d*(m+1))*Real.exp ((d:ℝ)*(θ m))*B := by
  let S := max 1 ‖spatialOperatorEntries‖
  let D := max 1 ‖spatialMatrixAction‖*S
  obtain ⟨e,he⟩ := exists_nat_ge (8+Real.log D)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt S (by norm_num : (1:ℝ) < 2)
  let u := k+2*(6*a+3)
  let d := u+(a+3)+16*e
  refine ⟨d,?_⟩
  intro P T B hP hT hTa hB m _ _ C
  let r := m+1
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hR : 1 ≤ r := Nat.succ_pos m
  have hScale (j : ℕ) : P^j ≤ P^(j*r) :=
    pow_le_pow_right₀ hP₁ (Nat.le_mul_of_pos_right j hR)
  have hFactorS : S ≤ P^(k*r) := hk.le.trans ((pow_le_pow_left₀ zero_le_two hP k).trans (hScale k))
  have hM : (6*a+3)*(m+2) ≤ (2*(6*a+3))*r := calc
    _ ≤ (6*a+3)*(2*r) := Nat.mul_le_mul_left _ (by dsimp only [r]; omega)
    _ = _ := by ring
  have hGeom : S*P^((6*a+3)*(m+2)) ≤ P^(u*r) := calc
    _ ≤ P^(k*r)*P^((2*(6*a+3))*r) :=
      mul_le_mul hFactorS (pow_le_pow_right₀ hP₁ hM) (pow_nonneg hP₀ _) (pow_nonneg hP₀ _)
    _ = _ := by rw [← pow_add]; exact congrArg (fun n : ℕ => P^n) (by dsimp only [u]; ring)
  have hCount : (r:ℝ) ≤ P^r :=
    (by exact_mod_cast r.lt_two_pow_self.le : (r:ℝ) ≤ (2:ℝ)^r).trans
      (pow_le_pow_left₀ zero_le_two hP r)
  have hThree : (3:ℝ)^r ≤ P^(2*r) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ zero_le_two hP 2)) r
  have hTime : T ≤ P^(a*r) := (le_add_of_nonneg_left zero_le_one).trans (hTa.trans (hScale a))
  have hInput : T*(r:ℝ)*(3:ℝ)^r ≤ P^((a+3)*r) := calc
    _ ≤ P^(a*r)*P^r*P^(2*r) :=
      mul_le_mul (mul_le_mul hTime hCount (Nat.cast_nonneg r) (pow_nonneg hP₀ _))
        hThree (by positivity) (mul_nonneg (pow_nonneg hP₀ _) (pow_nonneg hP₀ _))
    _ = _ := by rw [← pow_add,← pow_add]; exact congrArg (fun n : ℕ => P^n) (by ring)
  have hPol := hStep m
  have hθ₀ := hθ m
  have hθ₁ := hθ (m+1)
  have hdE : 16*(e:ℝ) ≤ (d:ℝ) := by
    exact_mod_cast (show 16*e ≤ d by dsimp only [d]; omega)
  have hExp : Real.exp ((8+Real.log D)*(θ (m+1))) ≤ Real.exp ((d:ℝ)*(θ m)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (e:ℝ)*(θ (m+1)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (e:ℝ)*(16*(θ m)) := mul_le_mul_of_nonneg_left hPol (Nat.cast_nonneg e)
      _ = (16*(e:ℝ))*(θ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdE (by positivity)
  have hPcost : (S*P^((6*a+3)*(m+2)))*(T*(r:ℝ)*(3:ℝ)^r) ≤ P^(d*r) := calc
    _ ≤ P^(u*r)*P^((a+3)*r) := mul_le_mul hGeom hInput (by positivity) (pow_nonneg hP₀ _)
    _ = P^((u+(a+3))*r) := by
      rw [Nat.add_mul u (a+3) r,pow_add P (u*r) ((a+3)*r)]
    _ ≤ P^(d*r) := pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right r (Nat.le_add_right _ _))
  calc
    _ = ((S*P^((6*a+3)*(m+2)))*(T*(r:ℝ)*(3:ℝ)^r))*
        (Real.exp ((8+Real.log D)*(θ (m+1)))*B) := by dsimp only [C,r,S,D]; ring
    _ ≤ P^(d*r)*(Real.exp ((d:ℝ)*(θ m))*B) :=
      mul_le_mul hPcost (mul_le_mul_of_nonneg_right hExp hB)
        (mul_nonneg (Real.exp_pos _).le hB) (pow_nonneg hP₀ _)
    _ = _ := (mul_assoc _ _ _).symm

theorem completeFlow_physicalBackground_orderCost (a : ℕ) :
    ∃ d : ℕ, ∀ {P T B : ℝ}, 2 ≤ P → 0 ≤ T → 1+T ≤ P^a → 0 ≤ B → ∀ m : ℕ,
      let S := max 1 ‖spatialOperatorEntries‖
      let D := max 1 ‖spatialMatrixAction‖*S
      let C := P^((6*a+3)*(m+2))*Real.exp ((8+Real.log D)*((m:ℝ)+2)^4)
      S*(C*(T*((m+1:ℕ):ℝ)*((3:ℝ)^(m+1)*B))) ≤
        P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^4)*B := by
  let θ (j : ℕ) := ((j:ℝ)+1)^4
  have hθ (j : ℕ) : 0 ≤ θ j := by dsimp only [θ]; positivity
  have hShift (j : ℕ) : θ (j+1) ≤ 16*θ j := by
    dsimp only [θ]
    push_cast
    calc
      _ ≤ (2*((j:ℝ)+1))^4 := pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) j]) 4
      _ = _ := by ring
  obtain ⟨d,h⟩ := completeFlow_physicalBackground_orderCost_of_envelope a θ hθ hShift
  refine ⟨d,?_⟩
  intro P T B hP hT ht hB m S D C
  have hOrder : ((m+1 : ℕ) : ℝ)+1 = (m:ℝ)+2 := by
    push_cast
    ring
  simpa only [θ,hOrder] using h hP hT ht hB m

theorem completeFlow_physicalBackground_orderCost_cubicLog (a : ℕ) :
    ∃ d : ℕ, ∀ {P T B : ℝ}, 2 ≤ P → 0 ≤ T → 1+T ≤ P^a → 0 ≤ B → ∀ m : ℕ,
      let S := max 1 ‖spatialOperatorEntries‖
      let D := max 1 ‖spatialMatrixAction‖*S
      let C := P^((6*a+3)*(m+2))*Real.exp ((8+Real.log D)*(((m:ℝ)+2)^3*max 1 (Real.log ((m:ℝ)+3))))
      S*(C*(T*((m+1:ℕ):ℝ)*((3:ℝ)^(m+1)*B))) ≤
        P^(d*(m+1))*Real.exp ((d:ℝ)*(((m:ℝ)+1)^3*max 1 (Real.log ((m:ℝ)+2))))*B := by
  let θ (n : ℕ) := ((n:ℝ)+1)^3*max 1 (Real.log ((n:ℝ)+2))
  have hθ (n : ℕ) : 0 ≤ θ n := mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  have hShift (n : ℕ) : θ (n+1) ≤ 16*θ n := by
    dsimp only [θ]
    push_cast
    convert flowLogCubic_succ n using 1 <;> ring_nf
  obtain ⟨d,h⟩ := completeFlow_physicalBackground_orderCost_of_envelope a θ hθ hShift
  refine ⟨d,?_⟩
  intro P T B hP hT ht hB m S D C
  have hOrder : ((m+1 : ℕ) : ℝ)+1 = (m:ℝ)+2 := by
    push_cast
    ring
  have hLogOrder : ((m+1 : ℕ) : ℝ)+2 = (m:ℝ)+3 := by
    push_cast
    ring
  simpa only [θ,hOrder,hLogOrder] using h hP hT ht hB m

end ChaplyginBlowup.Acoustic
