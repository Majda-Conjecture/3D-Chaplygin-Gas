import ChaplyginBlowup.JacobiMassBound
import Mathlib.Analysis.Real.Pi.Bounds

/-! The lifespan and density-exponential factors in the ordinary-source trace bound. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

/-- Combining the displacement estimate, the reflected velocity equation,
and the actual time trace inequality gives the manuscript's ordinary-source
bound with explicit universal constant two. -/
theorem jacobi_trace_bound {T κ R A K U D G S : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hR : 0 ≤ R) (hA : 0 ≤ A) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hU : let a := T / Real.pi * Real.exp (R / 2)
          U ≤ (1 + A * a) * (a / κ) * G)
    (hD : D ≤ G + K * U) (hS : S ≤ U / Real.sqrt T + Real.sqrt T * D) :
    S ≤ 2 * (Real.sqrt T / κ * Real.exp R * (1 + T * A) * (1 + T * K) * G) := by
  let a := T / Real.pi * Real.exp (R / 2)
  let R₁ := Real.exp R
  let t := Real.sqrt T
  have ht : 0 < t := Real.sqrt_pos.mpr hT
  have hts : t ^ 2 = T := Real.sq_sqrt hT.le
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hTR : T / Real.pi ≤ T := div_le_self hT.le hπ
  have hTR₀ : 0 ≤ T / Real.pi := div_nonneg hT.le Real.pi_pos.le
  have hExp : Real.exp (R / 2) ≤ R₁ := Real.exp_le_exp.mpr (by linarith)
  have hExpSq : Real.exp (R / 2) ^ 2 = R₁ := by
    rw [pow_two, ← Real.exp_add, add_halves]
  have ha : a ≤ T * R₁ :=
    mul_le_mul hTR hExp (Real.exp_pos _).le hT.le
  have haSq : a ^ 2 ≤ T ^ 2 * R₁ := by
    change (T / Real.pi * Real.exp (R / 2)) ^ 2 ≤ _
    rw [mul_pow, hExpSq]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hTR₀ hT.le).mpr hTR) (Real.exp_pos _).le
  have hJ : (1 + A * a) * (a / κ) ≤ T / κ * R₁ * (1 + T * A) := by
    have hNum : a + A * a ^ 2 ≤ T * R₁ + A * (T ^ 2 * R₁) :=
      add_le_add ha (mul_le_mul_of_nonneg_left haSq hA)
    calc
      _ = (a + A * a ^ 2) / κ := by ring
      _ ≤ (T * R₁ + A * (T ^ 2 * R₁)) / κ := div_le_div_of_nonneg_right hNum hκ.le
      _ = _ := by ring
  have hU' : U ≤ (T / κ * R₁ * (1 + T * A)) * G :=
    hU.trans (mul_le_mul_of_nonneg_right hJ hG)
  let H := t / κ * R₁ * (1 + T * A) * (1 + T * K) * G
  have hScale : t⁻¹ + t * K = (1 + T * K) / t := by
    rw [← hts]
    field_simp [ht.ne']
  have hTκ : T / κ = (t * t) / κ := by rw [← hts, pow_two]
  have hFac : 0 ≤ t⁻¹ + t * K := add_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg ht.le hK)
  have htG : t * G ≤ H := by
    have hκInv : t ≤ t / κ := (le_div_iff₀ hκ).mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hκ₁ ht.le)
    have h₁ : 1 ≤ R₁ := Real.one_le_exp hR
    have h₂ : 1 ≤ 1 + T * A := le_add_of_nonneg_right (mul_nonneg hT.le hA)
    have h₃ : 1 ≤ 1 + T * K := le_add_of_nonneg_right (mul_nonneg hT.le hK)
    have hP : t ≤ t / κ * R₁ * (1 + T * A) * (1 + T * K) := calc
      _ ≤ t / κ := hκInv
      _ ≤ t / κ * R₁ := le_mul_of_one_le_right (by positivity) h₁
      _ ≤ t / κ * R₁ * (1 + T * A) := le_mul_of_one_le_right (by positivity) h₂
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃
    exact mul_le_mul_of_nonneg_right hP hG
  change S ≤ 2 * H
  calc
    S ≤ U / t + t * (G + K * U) := hS.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD ht.le))
    _ = t * G + (t⁻¹ + t * K) * U := by ring
    _ ≤ t * G + (t⁻¹ + t * K) * ((T / κ * R₁ * (1 + T * A)) * G) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hU' hFac)
    _ = t * G + H := by
      rw [hScale, hTκ]
      dsimp only [H]
      field_simp [ht.ne', hκ.ne']
    _ ≤ _ := by linarith only [htG]

end ChaplyginBlowup.Acoustic
