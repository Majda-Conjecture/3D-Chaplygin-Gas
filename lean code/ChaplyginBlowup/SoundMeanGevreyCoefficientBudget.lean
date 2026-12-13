import ChaplyginBlowup.SoundMeanCoefficientBounds
import ChaplyginBlowup.SeedGevreySpatialShift
import ChaplyginBlowup.SymmetricSlabGevreyCommutator

/-! The coefficient budgets in the seed mean equation are read from the
actual multiplication operators on the spatial Hilbert space. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Seed

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Op" => (H →L[ℝ] H)

theorem soundMean_principalGevreyBudget_le {r R C : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hRadius : r*(3*(4*R)) ≤ 1/2) (N : ℕ) (Z : Space → AcousticFibre) (hZ : ContDiff ℝ ∞ Z)
    (hBound : SpatialGevreySup Z C R) (rest : AcousticFibre) (i : Fin 3) (A : List Space → Op)
    (hA : ∀ l (u : H), (A l u : Space → AcousticFibre) =ᵐ[volume]
      fun x => orderedDerivative l (soundPrincipal (axis i) ∘ (fun y => rest+Z y)) x (u x)) :
    let a (l : List (Fin 3)) := ‖A (l.map axis)‖
    r⁻¹ * (∑ m ∈ range (N+1), seedGevreyWeight r m*(if m=0 then 0 else coordinateWordSum a m)) ≤
      6*(‖soundPrincipal (axis i)‖*C*(4*R)) := by
  intro a
  let M := soundPrincipal (axis i)
  have hM : 0 ≤ ‖M‖*C := mul_nonneg (norm_nonneg M) hC
  have hAn (l : List (Fin 3)) (hl : l ≠ []) : a l ≤ (‖M‖*C)*R^l.length*(l.length.factorial:ℝ)^2 := by
    apply norm_soundCoefficientOnSpatialL2_le_of_ae _ _
      (mul_nonneg (mul_nonneg hM (pow_nonneg hR _)) (sq_nonneg _)) _ (hA _)
    intro x
    rw [sound_meanPrincipal_positiveJet_eq Z hZ rest i l hl]
    exact ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBound l x) (norm_nonneg M))).trans_eq (by ring)
  exact (principalCoefficient_budget_le_shifted N hr (coordinateWordSum a)
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _)).trans
    (seedGevrey_shifted_coordinateWordSum_le hr hR hM hRadius N a hAn)

theorem soundMean_lowerGevreyBudget_le {r R C : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hRadius : r*(3*(4*R)) ≤ 1/2) (N : ℕ) (Z : Space → AcousticFibre) (hZ : ContDiff ℝ ∞ Z)
    (hBound : ∀ l : List (Fin 3), l ≠ [] → ∀ x,
      ‖orderedDerivative (l.map axis) Z x‖ ≤ C*R^l.length*(l.length.factorial:ℝ)^2)
    (B : List Space → Op)
    (hB : ∀ l (u : H), (B l u : Space → AcousticFibre) =ᵐ[volume]
      fun x => orderedDerivative l (linearSoundLowerFromSpatialDerivative ∘ fderiv ℝ Z) x (u x)) :
    seedWordPartial r N (fun l => B (l.map axis)) ≤
      2*((∑ i : Fin 3, ‖(soundPrincipal (axis i)).flip‖)*(C*(4*R))) := by
  let M := (∑ i : Fin 3, ‖(soundPrincipal (axis i)).flip‖)*(C*(4*R))
  have hR' : 0 ≤ 4*R := mul_nonneg (by norm_num) hR
  have hM : 0 ≤ M := mul_nonneg
    (sum_nonneg fun i _ => norm_nonneg (soundPrincipal (axis i)).flip) (mul_nonneg hC hR')
  apply seedWordPartial_le_of_factorial_growth hr hR' hM hRadius N
  intro l
  exact norm_soundCoefficientOnSpatialL2_le_of_ae _ _
    (mul_nonneg (mul_nonneg hM (pow_nonneg hR' _)) (sq_nonneg _))
    (sound_meanLower_jet_norm_le Z hZ hC hR hBound l) (hB _)

theorem soundMean_timePrincipalGevreyBudget_le {r R C : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hRadius : r*(3*R) ≤ 1/2) (N : ℕ) (D : Space → AcousticFibre) (hD : ContDiff ℝ ∞ D)
    (hBound : SpatialGevreySup D C R) (i : Fin 3) (A : List Space → Op)
    (hA : ∀ l (u : H), (A l u : Space → AcousticFibre) =ᵐ[volume]
      fun x => orderedDerivative l (soundPrincipal (axis i) ∘ D) x (u x)) :
    seedWordPartial r N (fun l => A (l.map axis)) ≤ 2*(‖soundPrincipal (axis i)‖*C) := by
  let M := soundPrincipal (axis i)
  have hM : 0 ≤ ‖M‖*C := mul_nonneg (norm_nonneg M) hC
  apply seedWordPartial_le_of_factorial_growth hr hR hM hRadius N
  intro l
  apply norm_soundCoefficientOnSpatialL2_le_of_ae _ _
    (mul_nonneg (mul_nonneg hM (pow_nonneg hR _)) (sq_nonneg _)) _ (hA _)
  intro x
  rw [orderedDerivative_map isOpen_univ _ M hD.contDiffOn (mem_univ x),Function.comp_apply]
  exact ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBound l x) (norm_nonneg M))).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
