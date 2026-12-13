import ChaplyginBlowup.AcousticFixedFiniteJacobiReadout

/-! Turn the original ordinary-source word bounds into the fixed Sobolev budget. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

theorem exists_fixed_finiteJacobiRegular_labelTimeSobolevNorm_bound
    (b d e : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ a : ℕ, ∀ {T P : ℝ} {n : ℕ}, 2 ≤ P → n < b →
    ∀ (src : List Space → TimeL2 T EnergySpace) {S B : ℝ}, 0 ≤ S → 0 ≤ B → B ≤ P^e →
    ∀ U : List Space → spaceFirstL2 T,
    (∀ w : List (Fin 3), w.length ≤ n+1 →
      ‖U (w.map axis)‖ ≤ K*(weightedInverseSourceSobolevNorm src (n+1)+(2:ℝ)^w.length*(3:ℝ)^(w.length+1)*
        (B*(P^d*(weightedInverseSourceSobolevNorm src n+S))))) →
    labelTimeSobolevNorm U (n+1) ≤ P^a*(weightedInverseSourceSobolevNorm src (n+1)+S) := by
  let C := (2:ℝ)^b*K*(1+(2:ℝ)^b*(3:ℝ)^(b+1))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨k+(e+d),?_⟩
  intro T P n hP hn src S B hS hB hBP U hU
  let D := (2:ℝ)^b*(3:ℝ)^(b+1)
  let F := weightedInverseSourceSobolevNorm src (n+1)+S
  let M := K*((1+D)*(P^(e+d)*F))
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hF : 0 ≤ F := add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _) hS
  have hLower : 0 ≤ weightedInverseSourceSobolevNorm src n+S :=
    add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _) hS
  have hBoundN : weightedInverseSourceSobolevNorm src n+S ≤ F :=
    add_le_add (weightedInverseSourceSobolevNorm_monotone src (Nat.le_succ n)) (le_refl S)
  have hBoundB : B*(P^d*(weightedInverseSourceSobolevNorm src n+S)) ≤ P^(e+d)*F := by
    rw [pow_add,mul_assoc]
    exact mul_le_mul hBP (mul_le_mul_of_nonneg_left hBoundN (by positivity))
      (by positivity) (by positivity)
  have hTop : weightedInverseSourceSobolevNorm src (n+1) ≤ P^(e+d)*F := calc
    _ ≤ F := le_add_of_nonneg_right hS
    _ ≤ _ := le_mul_of_one_le_left hF (one_le_pow₀ hP₁)
  have hWords (w : List (Fin 3)) (hw : w.length ≤ n+1) : ‖U (w.map axis)‖ ≤ M := by
    have hFactors : (2:ℝ)^w.length*(3:ℝ)^(w.length+1) ≤ D :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    have hTerm := mul_le_mul hFactors hBoundB (by positivity) (by dsimp only [D]; positivity)
    calc
      _ ≤ _ := (hU w hw).trans (mul_le_mul_of_nonneg_left (add_le_add hTop hTerm) hK)
      _ = M := by dsimp only [M]; ring
  have hM : 0 ≤ M := by dsimp only [M,D]; positivity
  have hLabel := labelTimeSobolevNorm_le_of_wordMaximum U (n+1) hM (fun j hj => by
    apply Finset.sup'_le
    intro I _
    exact hWords (List.ofFn I) (by simpa only [List.length_ofFn] using hj))
  calc
    _ ≤ (2:ℝ)^(n+1)*M := hLabel
    _ ≤ (2:ℝ)^b*M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hM
    _ = C*(P^(e+d)*F) := by dsimp only [M,C,D]; ring
    _ ≤ P^k*(P^(e+d)*F) := mul_le_mul_of_nonneg_right
      (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)) (by positivity)
    _ = _ := by simp only [pow_add,mul_assoc,F]

end ChaplyginBlowup.Acoustic
