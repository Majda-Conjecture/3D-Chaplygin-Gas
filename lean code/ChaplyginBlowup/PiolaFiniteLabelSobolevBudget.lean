import ChaplyginBlowup.PiolaFixedSobolevBudget
import ChaplyginBlowup.PiolaFiniteFixedOrderBudget

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12500000 in
/-- Apply the projected fixed-coordinate estimate to the Sobolev norms of
the label velocity and both sources. The high coefficient norm occurs
only in the term multiplying the fixed low-order source norm. -/
theorem exists_piolaFiniteFixedOrder_labelSobolev_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {b m n : ℕ}, 4 ≤ b → b ≤ m → m ≤ n →
    ∀ (G D : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : FinitePiolaSpatialCoefficients T n G)
      (hD : FinitePiolaSpatialCoefficients T n D)
      (hGbase : ∀ l : List Space, l.length ≤ b → MemLp (G l) ∞ (labelSlabMeasure T))
      (hDbase : ∀ l : List Space, l.length ≤ b → MemLp (D l) ∞ (labelSlabMeasure T))
      (u d₀ d₁ : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo n u),
    ∀ {B₀ B₁ Bsup : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ Bsup →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G (I.map axis) z‖ ≤ Bsup) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D (I.map axis) z‖ ≤ Bsup) →
    (∀ C ∈ ({G,D} : Set (List Space → SpaceTime → Space →L[ℝ] Space)),
      ∃ C₀ : List Space → SpaceTime → Space →L[ℝ] Space,
        let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (C₀ j (t,x))
        ∀ᵐ t ∂timeMeasure T,
          (∀ j ≠ [], ∀ x, C₀ j (t,x) = C j (t,x)) ∧
          (∀ j, ContDiff ℝ ∞ (a t j)) ∧
          (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
          (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
          (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ B₀) ∧
          ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ B₁) →
    (∀ l : List Space, l.length ≤ m → κ*‖u l‖ ≤
      ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G j)) u l‖+
      (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D j)) u l‖) →
    let F (r : ℕ) := labelTimeSobolevNorm d₀ r+(T/Real.pi)*labelTimeSobolevNorm d₁ r
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^b*Bsup/κ)
    let L := R₀^(1+2*b)*(F b/κ)
    let C₀ := (1+T/Real.pi)*K*B₀*(6:ℝ)^m
    let C₁ := (1+T/Real.pi)*K*B₁*(2:ℝ)^m*(3:ℝ)^(b+1)
    let R := max 2 (C₀/κ)
    let S := L+(F m+C₁*L)/κ
    labelTimeSobolevNorm u m ≤ (2:ℝ)^m*(R^(1+2*(m-b))*S) := by
  obtain ⟨K,hK,hBound⟩ := exists_piolaFiniteFixedOrder_wordMaximum_bound
  refine ⟨K,hK,?_⟩
  intro T κ hT hκ b m n hb hbm hmn G D hG hD hGbase hDbase u d₀ d₁ hu B₀ B₁ Bsup
    hB₀ hB₁ hBsup hGsup hDsup hCoeff hEq F R₀ L C₀ C₁ R S
  have hF (r : ℕ) : 0 ≤ F r := add_nonneg (labelTimeSobolevNorm_nonneg _ _)
    (mul_nonneg (div_nonneg hT Real.pi_pos.le) (labelTimeSobolevNorm_nonneg _ _))
  have hSource {j r : ℕ} (hj : j ≤ r) :
      spatialWordMaximum d₀ j+(T/Real.pi)*spatialWordMaximum d₁ j ≤ F r :=
    add_le_add (spatialWordMaximum_le_labelTimeSobolevNorm d₀ hj)
      (mul_le_mul_of_nonneg_left (spatialWordMaximum_le_labelTimeSobolevNorm d₁ hj)
        (div_nonneg hT Real.pi_pos.le))
  have hU : ∀ j ≤ m, spatialWordMaximum u j ≤ R^(1+2*(m-b))*S :=
    hBound hT hκ hb hbm hmn G D hG hD hGbase hDbase u d₀ d₁ hu hB₀ hB₁ hBsup (hF b) (hF m)
      hGsup hDsup (fun _ hj => hSource hj) (fun _ hj => hSource hj) hCoeff hEq
  exact labelTimeSobolevNorm_le_of_wordMaximum u m
    ((spatialWordMaximum_nonneg u 0).trans (hU 0 (Nat.zero_le m))) hU

end ChaplyginBlowup.Acoustic
