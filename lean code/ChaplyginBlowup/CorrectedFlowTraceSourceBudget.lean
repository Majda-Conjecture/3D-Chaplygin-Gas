import ChaplyginBlowup.WeightedInversePhysicalNorm

/-! Constants in the corrected-field time trace. The high velocity
coefficient is paired only with the fixed low norm of z. -/
noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 1600000 in
theorem correctedFlowTrace_source_factor {k T P D A A₀ Γ z z₀ f L H w : ℝ} {b n : ℕ}
    (hk : 3 ≤ k) (hT : 0 < T) (hP : 0 < P) (hD : 0 ≤ D) (hA : 0 ≤ A) (hAl : 0 ≤ A₀)
    (hG : 0 ≤ Γ) (hz : 0 ≤ z) (hz₀ : 0 ≤ z₀) (hf : 0 ≤ f) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (h₂ : (2:ℝ)^n ≤ k) (h₃l : (3:ℝ)^(b+1) ≤ k) (h₃ : (3:ℝ)^(n+1) ≤ k)
    (ht : Real.sqrt T ≤ k) (hti : (Real.sqrt T)⁻¹ ≤ k)
    (hp : Real.sqrt P ≤ k) (hpi : (Real.sqrt P⁻¹)⁻¹ ≤ k)
    (hDk : D ≤ k) (hAk : 1+A₀ ≤ k) (hGk : Γ ≤ k)
    (hzk : z ≤ k*H) (hfk : f ≤ k*H) (hz₀k : z₀ ≤ k*L) (hAH : A*L ≤ k*H)
    (hw : w ≤ (2:ℝ)^n*(Real.sqrt P⁻¹)⁻¹*
        (Real.sqrt P*z/Real.sqrt T +Real.sqrt T*(Real.sqrt P*f+
          3*(Real.sqrt P*((2:ℝ)^n*D)*(A*((3:ℝ)^(b+1)*z₀)+(1+A₀)*((3:ℝ)^(n+1)*z)))+
          D*Γ*(Real.sqrt P*z)))) :
    w ≤ k^13*H := by
  have hk₁ : 1 ≤ k := by linarith
  have hk₀ : 0 ≤ k := zero_le_one.trans hk₁
  have bound (i j : ℕ) (hij : i ≤ j) : k^i*H ≤ k^j*H :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₁ hij) hH
  have add_bound {x y : ℝ} (i : ℕ) (hx : x ≤ k^i*H) (hy : y ≤ k^i*H) :
      x+y ≤ k^(i+1)*H := calc
    _ ≤ k^i*H+k^i*H := add_le_add hx hy
    _ = 2*(k^i*H) := (two_mul _).symm
    _ ≤ k*(k^i*H) := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ k) (by positivity)
    _ = _ := by rw [pow_succ']; ring
  have hTop : A*((3:ℝ)^(b+1)*z₀) ≤ k^3*H := calc
    _ ≤ A*(k*(k*L)) := mul_le_mul_of_nonneg_left (mul_le_mul h₃l hz₀k hz₀ hk₀) hA
    _ = k^2*(A*L) := by ring
    _ ≤ k^2*(k*H) := mul_le_mul_of_nonneg_left hAH (sq_nonneg _)
    _ = _ := by ring
  have hLo : (1+A₀)*((3:ℝ)^(n+1)*z) ≤ k^3*H := calc
    _ ≤ k*(k*(k*H)) := mul_le_mul hAk (mul_le_mul h₃ hzk hz hk₀) (by positivity) hk₀
    _ = _ := by ring
  have hComm := add_bound 3 hTop hLo
  have hC : 3*(Real.sqrt P*((2:ℝ)^n*D)*(A*((3:ℝ)^(b+1)*z₀)+(1+A₀)*((3:ℝ)^(n+1)*z))) ≤
      k^8*H := calc
    _ ≤ k*(k*(k*k)*(k^4*H)) := mul_le_mul hk
      (mul_le_mul (mul_le_mul hp (mul_le_mul h₂ hDk hD hk₀) (by positivity) hk₀)
        hComm (by positivity) (by positivity)) (by positivity) hk₀
    _ = _ := by ring
  have hF : Real.sqrt P*f ≤ k^2*H := (mul_le_mul hp hfk hf hk₀).trans_eq (by ring)
  have hΓ : D*Γ*(Real.sqrt P*z) ≤ k^4*H :=
    (mul_le_mul (mul_le_mul hDk hGk hG hk₀) (mul_le_mul hp hzk hz hk₀)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hTime : Real.sqrt P*z/Real.sqrt T ≤ k^3*H := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul hp hzk hz hk₀) hti (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (by positivity)).trans_eq (by ring)
  have hSum₃ : Real.sqrt P*f+
      3*(Real.sqrt P*((2:ℝ)^n*D)*(A*((3:ℝ)^(b+1)*z₀)+(1+A₀)*((3:ℝ)^(n+1)*z)))+
      D*Γ*(Real.sqrt P*z) ≤ k^9*H := calc
    _ ≤ k^8*H+k^8*H+k^8*H := add_le_add
      (add_le_add (hF.trans (bound 2 8 (by decide))) hC) (hΓ.trans (bound 4 8 (by decide)))
    _ = 3*(k^8*H) := by ring
    _ ≤ k*(k^8*H) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring
  have hTime' := mul_le_mul ht hSum₃ (by positivity) hk₀
  have hAll := add_bound 10 (hTime.trans (bound 3 10 (by decide))) (hTime'.trans_eq (by ring))
  exact hw.trans ((mul_le_mul (mul_le_mul h₂ hpi (by positivity) hk₀) hAll (by positivity)
    (by positivity)).trans_eq (by ring))

set_option maxHeartbeats 4700000 in
theorem correctedVelocity_trace_original_cost {T P D : ℝ}
    (hT : 0 < T) (hP : 2 ≤ P) (hD : 0 ≤ D) {a b n : ℕ} (hbn : b ≤ n)
    (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (Z J : List Space → spaceFirstL2 T) (W S V : List Space → Trace T SpatialL2) {L H : ℝ}
    (hL : 0 ≤ L) (hH : 0 ≤ H) :
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    let θ := ((n:ℝ)+1)^3*Real.log ((n:ℝ)+2)
    let C (d : ℕ) := P^(d*(n+1))*Real.exp ((d:ℝ)*θ)
    let z := labelTimeSobolevNorm Z n
    let z₀ := labelTimeSobolevNorm Z b
    let f := labelTimeSobolevNorm J n
    let A := ‖spatialSobolevTraceSize U n‖
    let A₀ := ‖spatialSobolevTraceSize U b‖
    let Γ := ‖spatialSobolevTraceSize G b‖
    B b ≤ P^a → D ≤ P^a → Real.sqrt T ≤ P^a → (Real.sqrt T)⁻¹ ≤ P^a →
    B n*L ≤ H → z₀ ≤ P^a*L → z ≤ C a*H → f ≤ C a*H →
    ‖spatialSobolevTraceSize S b‖ ≤ P^a*L → ‖spatialSobolevTraceSize S n‖ ≤ C a*H →
    ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^n*(Real.sqrt P⁻¹)⁻¹*
      (Real.sqrt P*z/Real.sqrt T+Real.sqrt T*(Real.sqrt P*f+
        3*(Real.sqrt P*((2:ℝ)^n*D)*(A*((3:ℝ)^(b+1)*z₀)+(1+A₀)*((3:ℝ)^(n+1)*z)))+
        D*Γ*(Real.sqrt P*z))) →
    ∀ p : ℕ,
    ‖spatialSobolevTraceSize V n‖ ≤ (2:ℝ)^n*(‖spatialSobolevTraceSize W n‖+
      P^(p*(n+1))*Real.exp (11*θ)*(‖spatialSobolevTraceSize S n‖+B n*‖spatialSobolevTraceSize S b‖)) →
    let d := 15*(a+p+13)
    ‖spatialSobolevTraceSize V n‖ ≤ C d*H := by
  intro B θ C z z₀ f A A₀ Γ hB hDP ht hti hBL hz₀ hz hf hs₀ hs hTrace p hV d
  let e := a+p+13
  let k := C e
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hθ : 0 ≤ θ := mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hC (i j : ℕ) (hi : i ≤ e) (hj : j ≤ e) :
      P^(i*(n+1))*Real.exp ((j:ℝ)*θ) ≤ k :=
    mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hi))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hθ))
      (Real.exp_pos _).le (by positivity)
  have hBase : P^(e*(n+1)) ≤ k :=
    le_mul_of_one_le_right (pow_nonneg hP₀ _) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg e) hθ))
  have hLift (j : ℕ) (hj : j ≤ e*(n+1)) : P^j ≤ k :=
    (pow_le_pow_right₀ hP₁ hj).trans hBase
  have he : 2 ≤ e := by dsimp only [e]; omega
  have hPow₂ : 2*(n+1) ≤ e*(n+1) := Nat.mul_le_mul_right _ he
  have h₃ (j : ℕ) (hj : j ≤ n+1) : (3:ℝ)^j ≤ k := calc
    _ ≤ (P^2)^j := pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (pow_le_pow_left₀ zero_le_two hP _)) _
    _ = P^(2*j) := (pow_mul P 2 j).symm
    _ ≤ _ := hLift _ ((Nat.mul_le_mul_left _ hj).trans hPow₂)
  have h₂ := (pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 3) n).trans (h₃ _ (Nat.le_succ n))
  have hk : 3 ≤ k := by simpa only [pow_one] using h₃ 1 (by omega)
  have hk₀ : 0 ≤ k := by linarith
  have hk₁ : 1 ≤ k := by linarith
  have he' : a ≤ e := by dsimp only [e]; omega
  have hPa := hLift a (he'.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)))
  have hCa := hC a a he' he'
  have hPp : P ≤ k := by simpa only [pow_one] using hLift 1 (by omega)
  have hsq : Real.sqrt P ≤ k := (Real.sqrt_le_self_iff.mpr (Or.inr hP₁)).trans hPp
  have hsr : (Real.sqrt P⁻¹)⁻¹ ≤ k := by simpa only [Real.sqrt_inv,inv_inv] using hsq
  have hA (j : ℕ) : 1+‖spatialSobolevTraceSize U j‖ ≤ B j := by
    have h := norm_spatialSobolevTraceSize_monotone U (show j ≤ j+2 by omega)
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [h,norm_nonneg (spatialSobolevTraceSize G (j+1)),norm_nonneg (spatialSobolevTraceSize E j)]
  have hG : Γ ≤ B b := by
    have h := norm_spatialSobolevTraceSize_monotone G (Nat.le_succ b)
    dsimp only [Γ,B,weightedInverseBackgroundSobolevNorm]
    linarith only [h,norm_nonneg (spatialSobolevTraceSize U (b+2)),norm_nonneg (spatialSobolevTraceSize E b)]
  have hA' : A ≤ B n := (le_add_of_nonneg_left zero_le_one).trans (hA n)
  have hAH := (mul_le_mul_of_nonneg_right hA' hL).trans (hBL.trans (le_mul_of_one_le_left hH hk₁))
  have hW := correctedFlowTrace_source_factor (k := k) hk hT (zero_lt_two.trans_le hP)
    hD (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (labelTimeSobolevNorm_nonneg _ _)
    (labelTimeSobolevNorm_nonneg _ _) (labelTimeSobolevNorm_nonneg _ _) hL hH
    h₂ (h₃ _ (Nat.succ_le_succ hbn)) (h₃ _ le_rfl) (ht.trans hPa) (hti.trans hPa)
    hsq hsr (hDP.trans hPa) ((hA b).trans (hB.trans hPa)) (hG.trans (hB.trans hPa))
    (hz.trans (mul_le_mul_of_nonneg_right hCa hH)) (hf.trans (mul_le_mul_of_nonneg_right hCa hH))
    (hz₀.trans (mul_le_mul_of_nonneg_right hPa hL)) hAH hTrace
  have hB₀ : 0 ≤ B n := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hBS : B n*‖spatialSobolevTraceSize S b‖ ≤ k*H := calc
    _ ≤ B n*(k*L) := mul_le_mul_of_nonneg_left (hs₀.trans (mul_le_mul_of_nonneg_right hPa hL)) hB₀
    _ = k*(B n*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBL hk₀
  have hSum : ‖spatialSobolevTraceSize S n‖+B n*‖spatialSobolevTraceSize S b‖ ≤ k^2*H := calc
    _ ≤ k*H+k*H := add_le_add (hs.trans (mul_le_mul_of_nonneg_right hCa hH)) hBS
    _ = 2*(k*H) := (two_mul _).symm
    _ ≤ k*(k*H) := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ k) (by positivity)
    _ = _ := by ring
  have hProj := hC p 11 (by dsimp only [e]; omega) (by dsimp only [e]; omega)
  have hProj' : P^(p*(n+1))*Real.exp (11*θ) ≤ k := by simpa using hProj
  have hSv := mul_le_mul hProj' hSum (by positivity) hk₀
  have hSv' : P^(p*(n+1))*Real.exp (11*θ)*(‖spatialSobolevTraceSize S n‖+B n*‖spatialSobolevTraceSize S b‖)
      ≤ k^13*H := (hSv.trans_eq (by ring : k*(k^2*H) = k^3*H)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₁ (by decide : 3 ≤ 13)) hH)
  have hResult : ‖spatialSobolevTraceSize V n‖ ≤ k^15*H := calc
    _ ≤ k*(k^13*H+k^13*H) := hV.trans (mul_le_mul h₂ (add_le_add hW hSv') (by positivity) hk₀)
    _ = k*(2*(k^13*H)) := by ring
    _ ≤ k*(k*(k^13*H)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ k) (by positivity)) hk₀
    _ = _ := by ring
  have h15 : k^15 = C d := by
    change (P^(e*(n+1))*Real.exp ((e:ℝ)*θ))^15 =
      P^((15*e)*(n+1))*Real.exp (((15*e:ℕ):ℝ)*θ)
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.cast_mul]
    congr 2 <;> push_cast <;> ring
  simpa only [h15] using hResult

end ChaplyginBlowup.Acoustic
