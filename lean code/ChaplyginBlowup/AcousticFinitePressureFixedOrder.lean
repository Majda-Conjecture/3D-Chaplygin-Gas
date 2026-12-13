import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.AcousticFiniteMassProjectionJets
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! The fixed-order pressure estimate reuses the finite density equation
for the original raw source and pressure, down to order zero. -/

noncomputable section

open Finset Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 11500000 in
theorem AcousticFinitePressureSpatialData.gradient_fixedSobolev_le
    {T κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) {n : ℕ}
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {D : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ D S F)
    (hCap : ∀ w : List (Fin 3), w.length ≤ n → ∀ᵐ z ∂labelSlabMeasure T,
      ‖orderedDerivative (w.map axis) (densityOperator (ρ z.1)) z.2‖ ≤ C) :
    labelTimeSobolevNorm Y.gradient n ≤
      (2:ℝ)^n*finiteMassProjectionWordFactor n κ C*labelTimeSobolevNorm Y.raw n := by
  let A := piolaSlabMultiplierTo n D
  let M := labelTimeSobolevNorm Y.raw n
  have hM : 0 ≤ M := labelTimeSobolevNorm_nonneg _ _
  have hA (w : List (Fin 3)) (hw : w.length ≤ n) : ‖A (w.map axis)‖ ≤ C := by
    have hl : (w.map axis).length ≤ n := by simpa only [List.length_map] using hw
    rw [show A (w.map axis) = spaceFirstSlabMultiplier (D _ hl) by
      simp only [A,piolaSlabMultiplierTo,dif_pos hl]]
    apply opNorm_le_bound _ hC
    intro u
    obtain ⟨v,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
    simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier (D _ hl)).le_of_opNorm_le
      (boundedL2Multiplier_norm_le (D _ hl) hC (hCap w hw)) _
  have hRaw (j : ℕ) (hj : j ≤ n) : spatialWordMaximum Y.raw j ≤ M :=
    spatialWordMaximum_le_labelTimeSobolevNorm _ hj
  have hRem := pressureRemainder_wordBound_of_densityEquation hκ n A Y.raw Y.gradient
    (fun l hl => (Y.density_equation l hl).1) hC hC hM
    (hA [] (Nat.zero_le n)) (fun w _ => hA w) hRaw
  let B := finiteMassProjectionWordFactor n κ C*M
  have hB : 0 ≤ B := by dsimp only [B,finiteMassProjectionWordFactor]; positivity
  have hGradient := labelTimeSobolevNorm_le_of_wordMaximum Y.gradient n hB
    (fun j hj => by
      apply sup'_le
      intro i _
      let l := (List.ofFn i).map axis
      have hRawWord : ‖Y.raw l‖ ≤ M := (norm_weakWord_le_maximum Y.raw i).trans (hRaw j hj)
      have hRemWord := (norm_weakWord_le_maximum (Y.raw-Y.gradient) i).trans (hRem j hj)
      change ‖Y.gradient l‖ ≤ B
      calc
        _ = ‖Y.raw l-(Y.raw-Y.gradient) l‖ := by rw [Pi.sub_apply,sub_sub_cancel]
        _ ≤ ‖Y.raw l‖+‖(Y.raw-Y.gradient) l‖ := norm_sub_le _ _
        _ ≤ _ := (add_le_add hRawWord hRemWord).trans_eq
          (by dsimp only [B,finiteMassProjectionWordFactor]; ring))
  exact hGradient.trans_eq (mul_assoc _ _ _).symm

set_option maxHeartbeats 8500000 in
theorem AcousticFinitePressureSpatialData.gradient_fixedSobolev_le_pow
    {T P : ℝ} (hP : 2 ≤ P) {n b a : ℕ} (hn : n ≤ b) {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {D : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T}
    (Y : AcousticFinitePressureSpatialData T n P⁻¹ ρ hρ D S F)
    (hCap : ∀ w : List (Fin 3), w.length ≤ n → ∀ᵐ z ∂labelSlabMeasure T,
      ‖orderedDerivative (w.map axis) (densityOperator (ρ z.1)) z.2‖ ≤ P^a) :
    labelTimeSobolevNorm Y.gradient n ≤
      P^(b+((b+a+1)*(1+2*b)+(a+2))+1)*labelTimeSobolevNorm Y.raw n := by
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  let d := b+a+1
  let e := d*(1+2*b)+(a+2)
  let R := max 2 ((2:ℝ)^n*P^a/P⁻¹)
  have hTwo : (2:ℝ)^n ≤ P^b :=
    (pow_le_pow_left₀ zero_le_two hP n).trans (pow_le_pow_right₀ hP₁ hn)
  have hR : R ≤ P^d := by
    apply max_le
    · exact hP.trans (by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ d by dsimp [d]; omega))
    · rw [div_eq_mul_inv,inv_inv]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hTwo (pow_nonneg hP₀.le _)) hP₀.le).trans_eq
        (by rw [show d = b+a+1 from rfl,pow_succ,pow_add])
  have hRPow : R^(1+2*n) ≤ P^(d*(1+2*b)) := calc
    _ ≤ (P^d)^(1+2*n) := pow_le_pow_left₀ (zero_le_two.trans (le_max_left _ _)) hR _
    _ = P^(d*(1+2*n)) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left _ (by omega))
  have hRatio : (P⁻¹+P^a)/P⁻¹ ≤ P^(a+2) := calc
    _ = 1+P^(a+1) := by rw [div_eq_mul_inv,inv_inv,add_mul,inv_mul_cancel₀ hP₀.ne',pow_succ]
    _ ≤ 2*P^(a+1) := by rw [two_mul]; exact add_le_add (one_le_pow₀ hP₁) le_rfl
    _ = P^(a+1)*2 := mul_comm _ _
    _ ≤ P^(a+1)*P := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = P^(a+2) := (pow_succ P (a+1)).symm
  have hFactor : finiteMassProjectionWordFactor n P⁻¹ (P^a) ≤ P^(e+1) := calc
    _ ≤ 1+P^(d*(1+2*b))*P^(a+2) := by
      change 1+R^(1+2*n)*((P⁻¹+P^a)/P⁻¹) ≤ _
      exact add_le_add le_rfl (mul_le_mul hRPow hRatio (by positivity) (by positivity))
    _ = 1+P^e := congrArg (fun q : ℝ => 1+q) (pow_add P (d*(1+2*b)) (a+2)).symm
    _ ≤ 2*P^e := by rw [two_mul]; exact add_le_add (one_le_pow₀ hP₁) le_rfl
    _ = P^e*2 := mul_comm _ _
    _ ≤ P^e*P := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := (pow_succ P e).symm
  have h := Y.gradient_fixedSobolev_le (inv_pos.mpr hP₀) (pow_nonneg hP₀.le _) hCap
  exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hTwo hFactor
    (by unfold finiteMassProjectionWordFactor; positivity) (by positivity))
    (labelTimeSobolevNorm_nonneg _ _)).trans_eq (by
      rw [← pow_add]
      exact congrArg (fun k : ℕ => P^k*labelTimeSobolevNorm Y.raw n) (by dsimp only [d,e]; omega)))

end ChaplyginBlowup.Acoustic
