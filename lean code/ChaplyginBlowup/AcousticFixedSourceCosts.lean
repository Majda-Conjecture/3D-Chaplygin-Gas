import ChaplyginBlowup.AcousticVelocityTimeWordControl
import ChaplyginBlowup.AcousticPredecessorPressureSource

/-! Fixed-order polynomial majorants for the actual four acoustic source costs. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 30000000 in
/-- The fixed-order costs of the actual sources use the given current velocity
norm, the original forcing and the preceding acoustic norm. The exponent is
chosen before the slab, the data, or the order `n < b`. -/
theorem exists_original_fixedAcousticSourceCosts_le_pow
    (b a₀ dFlux dExt dScalar dVelocity dPressure dρ dTrace : ℕ) :
    ∃ e : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n < b →
    let Ic := Icc (0:ℝ) T
    let m := n+1
    ∀ (W : List Space → Trace T EnergySpace) (U : List Space → Trace T SpatialL2)
      (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo n (fun l => W l s)) →
    ∀ prev : ℝ, 0 ≤ prev → ‖spatialSobolevTraceSize W n‖ ≤ P^dTrace*prev →
    let rhs := weightedInverseSourceSobolevNorm X m+prev+‖spatialSobolevTraceSize U m‖
    let Cρ := P^dρ*(weightedInverseSourceSobolevNorm X n+prev)
    let Cflux := (2:ℝ)^(n+2)*P^dFlux*(Real.sqrt T*‖spatialSobolevTraceSize W n‖)
    let Rw (k : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^k*(3:ℝ)^(k+1))*
      (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)))*‖acousticVectorInsert‖
    let Hext (k : ℕ) := ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm X k+
      Rw k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)
    let Cext := ((2:ℝ)^m*(3:ℝ)^(m+1))*((‖ContinuousLinearMap.mul ℝ ℝ‖*P^dExt)*Hext m)
    let Ccomm := (2:ℝ)^m*P^dScalar*‖timeSpatialWordControl (fun j => traceToLp hT.le (W j)) n‖
    let U₁ (j : List Space) := acousticVectorInsert.compLeftContinuous ℝ Ic (U j)
    let S (Z : List Space → Trace T EnergySpace) :=
      (2:ℝ)^m*P^dPressure*‖timeSpatialWordControl (fun j => traceToLp hT.le (Z j)) n‖
    let V₀ := (3*P^dVelocity+P^dVelocity*(|a|/(2*R)))*(Real.sqrt T*‖spatialSobolevTraceSize U m‖)
    let Cpressure := Real.sqrt T*(‖acousticVectorL2‖*weightedInverseSourceSobolevNorm X m+V₀+Cρ+S W+S U₁)
    (0 ≤ Cflux ∧ 0 ≤ Cext ∧ 0 ≤ Ccomm ∧ 0 ≤ Cpressure) ∧
    Cflux ≤ P^e*rhs ∧ Cext ≤ P^e*rhs ∧ Ccomm ≤ P^e*rhs ∧ Cpressure ≤ P^e*rhs := by
  let Ns := ‖acousticScalarL2‖
  let Nv := ‖acousticVectorL2‖
  let Nmul := ‖ContinuousLinearMap.mul ℝ ℝ‖
  let D := (2:ℝ)^b*(3:ℝ)^(b+1)
  let K := Ns*D*(‖staticScalarFeedbackMap‖*((3:ℝ)/2*(2:ℝ)^((b+1)^2)))*‖acousticVectorInsert‖
  let A₀ := 5+(2:ℝ)^(b+2)+(3:ℝ)^(b+1)+D+Ns+Nv+Nmul+K
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt A₀ (by norm_num : (1:ℝ)<2)
  let u := a₀+dFlux+dExt+dScalar+dVelocity+dPressure+dρ+dTrace+k
  refine ⟨u*7,?_⟩
  intro T a R P hT hR hP ha hTs n hn Ic m W U X hW prev hPrev hWbd rhs Cρ
    Cflux Rw Hext Cext Ccomm U₁ S V₀ Cpressure
  let A := P^u
  let Z (i : ℕ) := A^i*rhs
  have hm : m ≤ b := Nat.succ_le_of_lt hn
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hN₀ : 0 ≤ A₀ := by dsimp only [A₀,D,K,Ns,Nv,Nmul]; positivity
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg X m) hPrev) (norm_nonneg _)
  have hPow {d : ℕ} (hd : d ≤ u) : P^d ≤ A := pow_le_pow_right₀ hP₁ hd
  have hA₀ : A₀ ≤ A := (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)).trans (hPow (by dsimp only [u]; omega))
  have hBasePos : 0 ≤ D ∧ 0 ≤ K := by dsimp only [D,K,Ns]; constructor <;> positivity
  have hA₀₅ : 5 ≤ A₀ := by
    have h₂ : 0 ≤ (2:ℝ)^(b+2) := by positivity
    have h₃ : 0 ≤ (3:ℝ)^(b+1) := by positivity
    have hExt : 0 ≤ Nmul := norm_nonneg (ContinuousLinearMap.mul ℝ ℝ)
    have hNs : 0 ≤ Ns := norm_nonneg acousticScalarL2
    have hNv : 0 ≤ Nv := norm_nonneg acousticVectorL2
    dsimp only [A₀]
    linarith only [hBasePos.1,hBasePos.2,hNs,hNv,hExt,h₂,h₃]
  have hA₅ : 5 ≤ A := hA₀₅.trans hA₀
  have hA : 0 ≤ A := by linarith only [hA₅]
  have hA₁ : 1 ≤ A := by linarith only [hA₅]
  have hZ (i : ℕ) : 0 ≤ Z i := mul_nonneg (pow_nonneg hA _) hRhs
  have hZmono {i j : ℕ} (hij : i ≤ j) : Z i ≤ Z j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA₁ hij) hRhs
  have hStep {x y : ℝ} (i : ℕ) (hx : x ≤ A) (hy : y ≤ Z i) (hy₀ : 0 ≤ y) : x*y ≤ Z (i+1) := by
    calc
      _ ≤ A*Z i := mul_le_mul hx hy hy₀ hA
      _ = _ := by dsimp only [Z]; rw [pow_succ]; ring
  have hz₀ : Z 0 = rhs := by simp [Z]
  have hW₀ : 0 ≤ ‖spatialSobolevTraceSize W n‖ := norm_nonneg _
  have hU₀ : 0 ≤ ‖spatialSobolevTraceSize U m‖ := norm_nonneg _
  have hSrc := weightedInverseSourceSobolevNorm_nonneg X m
  have hSrcD : weightedInverseSourceSobolevNorm X m ≤ rhs := by dsimp only [rhs]; linarith only [hPrev,hU₀]
  have hU : ‖spatialSobolevTraceSize U m‖ ≤ Z 0 := by rw [hz₀]; dsimp only [rhs]; linarith only [hPrev,hSrc]
  have hWb : ‖spatialSobolevTraceSize W n‖ ≤ Z 1 := hWbd.trans (hStep 0
    (hPow (by dsimp only [u]; omega)) (by rw [hz₀]; dsimp only [rhs]; linarith only [hSrc,hU₀]) hPrev)
  have hTime : Real.sqrt T ≤ A := hTs.trans (hPow (by dsimp only [u]; omega))
  have hBound : (2:ℝ)^(b+2) ≤ A ∧ (3:ℝ)^(b+1) ≤ A ∧ D ≤ A ∧ Ns ≤ A ∧ Nv ≤ A ∧ Nmul ≤ A ∧ K ≤ A := by
    have h₂ : 0 ≤ (2:ℝ)^(b+2) := by positivity
    have h₃ : 0 ≤ (3:ℝ)^(b+1) := by positivity
    have hNs : 0 ≤ Ns := norm_nonneg _
    have hNv : 0 ≤ Nv := norm_nonneg _
    have hMul : 0 ≤ Nmul := norm_nonneg (ContinuousLinearMap.mul ℝ ℝ)
    dsimp only [A₀] at hA₀
    exact ⟨by linarith only [h₂,h₃,hNs,hNv,hMul,hBasePos.1,hBasePos.2,hA₀],
      by linarith only [h₂,h₃,hNs,hNv,hMul,hBasePos.1,hBasePos.2,hA₀],
      by linarith only [h₂,h₃,hNs,hNv,hMul,hBasePos.1,hBasePos.2,hA₀],
      by linarith only [h₂,h₃,hNs,hNv,hMul,hBasePos.1,hBasePos.2,hA₀],
      by linarith only [h₂,h₃,hNs,hNv,hMul,hBasePos.1,hBasePos.2,hA₀],
      by linarith only [h₂,h₃,hNs,hNv,hMul,hBasePos.1,hBasePos.2,hA₀],
      by linarith only [h₂,h₃,hNs,hNv,hMul,hBasePos.1,hBasePos.2,hA₀]⟩
  obtain ⟨h₂,h₃,hD,hNs,hNv,hMul,hK⟩ := hBound
  have hTwo {j : ℕ} (hj : j ≤ b+2) : (2:ℝ)^j ≤ A :=
    (pow_le_pow_right₀ (by norm_num) hj).trans h₂
  have hThree {j : ℕ} (hj : j ≤ b+1) : (3:ℝ)^j ≤ A :=
    (pow_le_pow_right₀ (by norm_num) hj).trans h₃
  have hCoord : (2:ℝ)^m*(3:ℝ)^(m+1) ≤ A :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) hm) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hm))
      (by positivity) (by positivity)).trans hD
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRinv : R⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hR
  have hRw : Rw m ≤ A := by
    dsimp only [Rw]
    rw [max_eq_left hRinv,one_pow,mul_one]
    have hAbs : |a| * R⁻¹ ≤ (3:ℝ)/2 := by
      simpa only [mul_one] using mul_le_mul ha hRinv (inv_nonneg.mpr hR₀.le) (by norm_num)
    have hBin : (2:ℝ)^((m+1)^2) ≤ (2:ℝ)^((b+1)^2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.succ_le_succ hm) 2)
    have hN : (2:ℝ)^m*(3:ℝ)^(m+1) ≤ D :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hm) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hm))
        (by positivity) (by positivity)
    have h : _ ≤ K := mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hN (norm_nonneg acousticScalarL2))
      (mul_le_mul_of_nonneg_left (mul_le_mul hAbs hBin (by positivity) (by norm_num))
        (norm_nonneg staticScalarFeedbackMap)) (by positivity) (by dsimp only [Ns,D]; positivity))
      (norm_nonneg acousticVectorInsert)
    exact h.trans hK
  have hFlux : Cflux ≤ Z 4 := by
    dsimp only [Cflux]
    rw [mul_assoc]
    exact hStep 3 (hTwo (by omega)) (hStep 2 (hPow (by dsimp only [u]; omega))
      (hStep 1 hTime hWb hW₀) (by positivity)) (by positivity)
  have hHext : Hext m ≤ Z 3 := by
    have h₁ : Ns*weightedInverseSourceSobolevNorm X m ≤ Z 2 :=
      (hStep 0 hNs (hz₀ ▸ hSrcD) hSrc).trans (hZmono (by decide))
    have h₂ : Rw m*(Real.sqrt T*‖spatialSobolevTraceSize U m‖) ≤ Z 2 :=
      hStep 1 hRw (hStep 0 hTime hU hU₀) (by positivity)
    calc
      _ ≤ 2*Z 2 := by dsimp only [Hext,Ns] at *; linarith only [h₁,h₂]
      _ ≤ _ := hStep 2 (by linarith only [hA₅]) le_rfl (hZ 2)
  have hExt : Cext ≤ Z 6 := by
    have hh : 0 ≤ Hext m := by dsimp only [Hext,Rw]; positivity
    calc
      _ = (2^m*3^(m+1))*(‖ContinuousLinearMap.mul ℝ ℝ‖*(P^dExt*Hext m)) := by dsimp only [Cext]; ring
      _ ≤ _ := hStep 5 hCoord (hStep 4 hMul (hStep 3 (hPow (by dsimp only [u]; omega)) hHext hh)
        (mul_nonneg (pow_nonneg hP₀.le _) hh)) (by positivity)
  have hWT := ((predecessor_traceToLp_spatialWord_bound hT.le W hW).2 n le_rfl).1
  have hWTime : ‖timeSpatialWordControl (fun j => traceToLp hT.le (W j)) n‖ ≤ Z 3 :=
    hWT.trans (hStep 2 (hThree (by omega)) (hStep 1 hTime hWb hW₀) (by positivity))
  have hUT := timeSpatialWordControl_of_velocityTrace hT.le U n
  have hUTime : ‖timeSpatialWordControl (fun j => traceToLp hT.le (U₁ j)) n‖ ≤ Z 3 :=
    hUT.trans (hStep 2 (hThree (by omega)) (hStep 1 hTime
      ((norm_spatialSobolevTraceSize_monotone U (Nat.le_succ n)).trans (hU.trans (hZmono (by decide))))
      (norm_nonneg _)) (by positivity))
  have hCom : Ccomm ≤ Z 5 := by
    dsimp only [Ccomm]
    rw [mul_assoc]
    exact hStep 4 (hTwo (by omega)) (hStep 3 (hPow (by dsimp only [u]; omega)) hWTime (norm_nonneg _)) (by positivity)
  have hS (V : List Space → Trace T EnergySpace)
      (hV : ‖timeSpatialWordControl (fun j => traceToLp hT.le (V j)) n‖ ≤ Z 3) : S V ≤ Z 5 := by
    dsimp only [S]
    rw [mul_assoc]
    exact hStep 4 (hTwo (by omega)) (hStep 3 (hPow (by dsimp only [u]; omega)) hV (norm_nonneg _)) (by positivity)
  have hDensity : Cρ ≤ Z 1 := by
    exact hStep 0 (hPow (by dsimp only [u]; omega)) (by
      rw [hz₀]
      exact (add_le_add (weightedInverseSourceSobolevNorm_monotone X (Nat.le_succ n)) (le_refl prev)).trans
        (le_add_of_nonneg_right hU₀)) (add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _) hPrev)
  have hvscale : 3+|a|/(2*R) ≤ A := by
    have hRatio : |a|/(2*R) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [ha,hR])
    linarith only [hRatio,hA₅]
  have hVel : V₀ ≤ Z 3 := by
    calc
      _ = (3+|a|/(2*R))*(P^dVelocity*(Real.sqrt T*‖spatialSobolevTraceSize U m‖)) := by dsimp only [V₀]; ring
      _ ≤ _ := hStep 2 hvscale (hStep 1 (hPow (by dsimp only [u]; omega)) (hStep 0 hTime hU hU₀)
        (by positivity)) (by positivity)
  have hρ₀ : 0 ≤ Cρ := mul_nonneg (pow_nonneg hP₀.le _) (add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _) hPrev)
  have hPush₀ : 0 ≤ Nv*weightedInverseSourceSobolevNorm X m+V₀+Cρ+S W+S U₁ := by
    have hForce := mul_nonneg (norm_nonneg acousticVectorL2) hSrc
    have hDrift : 0 ≤ V₀ := by dsimp only [V₀]; positivity
    have hFeedback (V : List Space → Trace T EnergySpace) : 0 ≤ S V := by dsimp only [S]; positivity
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hForce hDrift) hρ₀) (hFeedback W)) (hFeedback U₁)
  have hPress : Cpressure ≤ Z 7 := by
    have hForce : Nv*weightedInverseSourceSobolevNorm X m ≤ Z 5 :=
      (hStep 0 hNv (hz₀ ▸ hSrcD) hSrc).trans (hZmono (by decide))
    have hSup : Nv*weightedInverseSourceSobolevNorm X m+V₀+Cρ+S W+S U₁ ≤ 5*Z 5 := by
      have hV := hVel.trans (hZmono (by decide : 3 ≤ 5))
      have hρ := hDensity.trans (hZmono (by decide : 1 ≤ 5))
      linarith only [hForce,hV,hρ,hS W hWTime,hS U₁ hUTime]
    exact hStep 6 hTime (hSup.trans (hStep 5 hA₅ le_rfl (hZ 5))) hPush₀
  have hz₇ : Z 7 = P^(u*7)*rhs := by dsimp only [Z,A]; rw [pow_mul]
  rw [← hz₇]
  refine ⟨?_,hFlux.trans (hZmono (by decide)),hExt.trans (hZmono (by decide)),
    hCom.trans (hZmono (by decide)),hPress⟩
  refine ⟨?_,?_,?_,mul_nonneg (Real.sqrt_nonneg _) hPush₀⟩
  · dsimp only [Cflux]; positivity
  · dsimp only [Cext,Hext,Rw]; positivity
  · dsimp only [Ccomm]; positivity

end ChaplyginBlowup.Acoustic
