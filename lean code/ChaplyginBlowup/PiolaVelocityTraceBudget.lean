import ChaplyginBlowup.PiolaVelocityTraceOrder
import ChaplyginBlowup.WeightedInverseBaseBudget

/-! Iterate the kinetic trace estimate for one continuous label velocity.
The fixed base uses bounded coefficient derivatives. In the high-order
iteration the high kinetic coefficient appears only in the inhomogeneous
term, multiplied by the bound already obtained at the fixed base. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6700000 in
theorem piolaVelocity_traceBase_wordNormSum_bound
    {T κ B E : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hE : 0 ≤ E) (b : ℕ)
    (K : Icc (0:ℝ) T → List Space → SpatialL2 →L[ℝ] SpatialL2)
    (Y : List Space → Trace T SpatialL2)
    (hK : ∀ t (l : List (Fin 3)), l ≠ [] → l.length ≤ b → ‖K t (l.map axis)‖ ≤ B)
    (hPoint : ∀ I : List (Fin 3), I.length ≤ b →
      let l := I.map axis
      ∃ R : Trace T SpatialL2,
      (∀ t, R t = spatialWeakCommutator (K t) (fun j => Y j t) l) ∧
      κ*‖Y l‖ ≤ E+2*‖R‖) :
    let A := max 2 (1+2*(6:ℝ)^b*B/κ)
    spatialWordNormSum Y b ≤ A^(1+2*b)*((3:ℝ)^b*E/κ) := by
  intro A
  let W := spatialWordNormSum Y
  let S := (3:ℝ)^b*E/κ
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hA : 2 ≤ A := le_max_left _ _
  have hA₁ : 1 ≤ A := one_le_two.trans hA
  have hW₀ : W 0 = ‖Y []‖ := by
    simp [W,spatialWordNormSum,Seed.coordinateWordSum,List.ofFn_zero]
  have h0 : W 0 ≤ A^1*S := by
    obtain ⟨R,hR,hBnd⟩ := hPoint [] (by simp)
    simp only [List.map_nil] at hR hBnd
    have hZero : R = 0 := by
      apply ContinuousMap.ext
      intro t
      simp only [hR,spatialWeakCommutator_nil,ContinuousMap.zero_apply]
    rw [hZero,norm_zero,mul_zero,add_zero] at hBnd
    have h3 : 1 ≤ (3:ℝ)^b := one_le_pow₀ (by norm_num)
    rw [hW₀,pow_one]
    exact ((le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hBnd)).trans
      ((div_le_div_of_nonneg_right (le_mul_of_one_le_left hE h3) hκ.le).trans
        (le_mul_of_one_le_left hS hA₁))
  have hStep (r : ℕ) (hr : r < b) : W (r+1) ≤ A^1*(W r+S) := by
    have hm : r+1 ≤ b := Nat.succ_le_of_lt hr
    have h := piolaVelocity_traceOrder_step_of_operatorBound (κ := κ) (E := E)
      (Nat.succ_pos r) hB K Y (fun t l hne hl => hK t l hne (hl.trans hm))
      (fun i => hPoint (List.ofFn i) (by simpa only [List.length_ofFn] using hm))
    change κ*W (r+1) ≤ (κ+2*(6:ℝ)^(r+1)*B)*W ((r+1)-1)+(3:ℝ)^(r+1)*E at h
    rw [Nat.add_sub_cancel] at h
    have hSix := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hm
    have hThree := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hm
    have hW := spatialWordNormSum_nonneg Y r
    have hCoef : 1+2*(6:ℝ)^(r+1)*B/κ ≤ A := by
      have hMonotone : 2*(6:ℝ)^(r+1)*B/κ ≤ 2*(6:ℝ)^b*B/κ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSix (by norm_num : (0:ℝ) ≤ 2)) hB) hκ.le
      exact (add_le_add le_rfl hMonotone).trans (le_max_right _ _)
    rw [pow_one]
    calc
      W (r+1) ≤ ((κ+2*(6:ℝ)^(r+1)*B)*W r+(3:ℝ)^(r+1)*E)/κ :=
        (le_div_iff₀ hκ).mpr (by simpa only [mul_comm (W (r+1))] using h)
      _ = (1+2*(6:ℝ)^(r+1)*B/κ)*W r+(3:ℝ)^(r+1)*E/κ := by
        field_simp [hκ.ne']
      _ ≤ A*W r+S := add_le_add
        (mul_le_mul_of_nonneg_right hCoef hW)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hThree hE) hκ.le)
      _ ≤ A*(W r+S) := by rw [mul_add]; exact add_le_add le_rfl (le_mul_of_one_le_left hS hA₁)
  exact weightedInverse_baseOrderBudget (a := 1) hA W (fun _ => S) hS (monotone_const) h0 hStep

set_option maxHeartbeats 6500000 in
theorem piolaVelocity_traceHigh_wordNormSum_bound
    {T κ C A₀ A₁ L E : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hL : 0 ≤ L) (hE : 0 ≤ E)
    {b m : ℕ} (hbm : b ≤ m)
    (Y : List Space → Trace T SpatialL2)
    (hBase : spatialWordNormSum Y b ≤ L)
    (hStep : ∀ j, b < j → j ≤ m →
      let D := C*(6:ℝ)^j
      κ*spatialWordNormSum Y j ≤ (κ+D*A₀)*spatialWordNormSum Y (j-1)+(3:ℝ)^j*E+D*A₁*L) :
    let D := C*(6:ℝ)^m
    let A := max 2 (1+D*A₀/κ)
    spatialWordNormSum Y m ≤ A^(1+2*(m-b))*(L+((3:ℝ)^m*E+D*A₁*L)/κ) := by
  intro D A
  let W := spatialWordNormSum Y
  let S := L+((3:ℝ)^m*E+D*A₁*L)/κ
  have hS' : 0 ≤ ((3:ℝ)^m*E+D*A₁*L)/κ := by dsimp only [D]; positivity
  have hS : 0 ≤ S := add_nonneg hL hS'
  have hA : 2 ≤ A := le_max_left _ _
  have hA₁' : 1 ≤ A := one_le_two.trans hA
  have h0 : W (b+0) ≤ A^1*S := by
    simpa only [add_zero,pow_one] using hBase.trans
      ((le_add_of_nonneg_right hS').trans (le_mul_of_one_le_left hS hA₁'))
  have hNext (r : ℕ) (hr : r < m-b) : W (b+(r+1)) ≤ A^1*(W (b+r)+S) := by
    let j := b+(r+1)
    have hj : j ≤ m := by dsimp only [j]; omega
    have hbj : b < j := by dsimp only [j]; omega
    have hprev : j-1 = b+r := by dsimp only [j]; omega
    have h := hStep j hbj hj
    dsimp only at h
    rw [hprev] at h
    have hSix := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hj) hC
    have hThree := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hj
    have hW := spatialWordNormSum_nonneg Y (b+r)
    have hCoef : 1+C*(6:ℝ)^j*A₀/κ ≤ A :=
      (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSix hA₀) hκ.le)).trans (le_max_right _ _)
    rw [pow_one]
    change W j ≤ _
    calc
      _ ≤ ((κ+C*(6:ℝ)^j*A₀)*W (b+r)+(3:ℝ)^j*E+C*(6:ℝ)^j*A₁*L)/κ :=
        (le_div_iff₀ hκ).mpr (by simpa only [mul_comm (W j)] using h)
      _ = (1+C*(6:ℝ)^j*A₀/κ)*W (b+r)+((3:ℝ)^j*E+C*(6:ℝ)^j*A₁*L)/κ := by
        field_simp [hκ.ne']
        ring
      _ ≤ A*W (b+r)+S := add_le_add
        (mul_le_mul_of_nonneg_right hCoef hW)
        ((div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hThree hE)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSix hA₁) hL)) hκ.le).trans
            (le_add_of_nonneg_left hL))
      _ ≤ A*(W (b+r)+S) := by rw [mul_add]; exact add_le_add le_rfl (le_mul_of_one_le_left hS hA₁')
  have h := weightedInverse_baseOrderBudget (a := 1) hA (fun r => W (b+r)) (fun _ => S)
    hS (monotone_const) h0 hNext
  simpa only [Nat.add_sub_of_le hbm,one_add_one_eq_two] using h

end ChaplyginBlowup.Acoustic
