import ChaplyginBlowup.LeadingProfileFrameWordCost
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Nonnegativity and the radius of the actual Gram array costs. -/

noncomputable section

namespace ChaplyginBlowup.Ray

open Finset

theorem closedProfileFrameWordCosts_nonneg {Cs A r H L θ frameNorm : ℝ} (N : ℕ)
    (hr : 0 ≤ r) (hH : 0 ≤ H) (hL : 0 ≤ L) (hFrame : 0 ≤ frameNorm) :
    let C := closedProfileFrameWordCosts Cs A r H L θ frameNorm N
    0 ≤ C.frame ∧ 0 ≤ C.projection ∧ 0 ≤ C.generator ∧ 0 ≤ C.transport := by
  intro C
  let Hq := frameNorm*H
  let Kf := 1+H
  let radius := 2*r*(1+3*Kf^2*Hq^2)
  let Ci := 2*Kf^2
  let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
  let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
  let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
  let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
  let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
  let Acap (k : ℕ) := 3*H*H*((k:ℝ)+1)*profileTimeFactor L k
  let ρ := 2*max r radius
  let cost (F : ℕ → ℝ) (o : ℕ) := ∑ j ∈ range (N+1),
    F j*ρ^(j+o)*Real.exp (Cs*(1+A)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)
  have hHq : 0 ≤ Hq := mul_nonneg hFrame hH
  have hCi : 0 ≤ Ci := mul_nonneg zero_le_two (sq_nonneg _)
  have hLp : 0 ≤ Lp := hL.trans (le_max_left _ _)
  have hρ : 0 ≤ ρ := mul_nonneg zero_le_two (hr.trans (le_max_left _ _))
  have hQ (k : ℕ) : 0 ≤ Qcap k := mul_nonneg hHq (profileTimeFactor_nonneg hLp k)
  have hI (k : ℕ) : 0 ≤ Icap k := mul_nonneg hCi (profileTimeFactor_nonneg hLp k)
  have hP (k : ℕ) : 0 ≤ Pcap k := sum_nonneg fun j _ => mul_nonneg (by norm_num) (mul_nonneg (hI j) (hQ (k-j)))
  have hB (k : ℕ) : 0 ≤ Bcap k := mul_nonneg zero_le_two
    (sum_nonneg fun j _ => mul_nonneg (by norm_num) (mul_nonneg (hP j) (hQ (k-j))))
  have hA (k : ℕ) : 0 ≤ Acap k := by
    dsimp only [Acap]
    positivity [profileTimeFactor_nonneg hL k]
  have h (F : ℕ → ℝ) (o : ℕ) (hF : ∀ j, 0 ≤ F j) : 0 ≤ cost F o :=
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hF j) (pow_nonneg hρ _)) (Real.exp_nonneg _)
  exact ⟨h _ 0 (fun j => mul_nonneg hHq (profileTimeFactor_nonneg hL j)),h _ 0 hP,h _ 1 hB,h _ 0 hA⟩

theorem closedProfileFrameWordRadius_le_exp {U r H frameNorm : ℝ}
    (hU : 1 ≤ U) (hr : 0 ≤ r) (hrU : r ≤ Real.exp U) (hH : 0 ≤ H) (hHU : H ≤ Real.exp U)
    (hFrame : 0 ≤ frameNorm) (hFrameU : frameNorm ≤ Real.exp U) :
    2*max r (2*r*(1+3*(1+H)^2*(frameNorm*H)^2)) ≤ Real.exp (15*U) := by
  let E := Real.exp U
  have hE : 2 ≤ E := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)
  have hE₀ : 0 ≤ E := Real.exp_nonneg _
  have hE₁ : 1 ≤ E := one_le_two.trans hE
  have hExp (k : ℕ) : E^k = Real.exp ((k:ℝ)*U) := by simp only [E,Real.exp_nat_mul]
  have hH₂ : 1+H ≤ E^2 := by
    calc
      _ ≤ E+E := add_le_add hE₁ hHU
      _ = 2*E := by ring
      _ ≤ E*E := mul_le_mul_of_nonneg_right hE hE₀
      _ = _ := (pow_two E).symm
  have hHq : frameNorm*H ≤ E^2 := by rw [pow_two]; exact mul_le_mul hFrameU hHU hH hE₀
  have h3 : (3:ℝ) ≤ E^3 :=
    ((show (3:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ zero_le_two hE 3))
  have hQuad : 3*(1+H)^2*(frameNorm*H)^2 ≤ E^11 := by
    calc
      _ ≤ E^3*(E^2)^2*(E^2)^2 := by gcongr
      _ = _ := by ring
  have hSum : 1+3*(1+H)^2*(frameNorm*H)^2 ≤ E^12 := by
    calc
      _ ≤ E^11+E^11 := add_le_add (one_le_pow₀ hE₁) hQuad
      _ = E^11*2 := by ring
      _ ≤ E^11*E := mul_le_mul_of_nonneg_left hE (pow_nonneg hE₀ _)
      _ = _ := (pow_succ E 11).symm
  have hInner : 2*r*(1+3*(1+H)^2*(frameNorm*H)^2) ≤ E^14 := by
    calc
      _ ≤ E*E*E^12 := by gcongr
      _ = _ := by ring
  have hRadius : r ≤ E^14 := hrU.trans (by simpa only [pow_one] using pow_le_pow_right₀ hE₁ (show 1 ≤ 14 by decide))
  calc
    _ ≤ E*E^14 := mul_le_mul hE (max_le hRadius hInner) (hr.trans (le_max_left _ _)) hE₀
    _ = E^15 := by rw [show (15:ℕ) = 1+14 by decide,pow_add,pow_one]
    _ = _ := by simpa using hExp 15

end ChaplyginBlowup.Ray
