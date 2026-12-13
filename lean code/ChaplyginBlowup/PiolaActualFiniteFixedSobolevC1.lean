import ChaplyginBlowup.PiolaActualCoefficientBudgetC1
import ChaplyginBlowup.PiolaFiniteLabelSobolevBudget

/-! Use the actual Gram and drift matrices in the fixed-label
Sobolev estimate. The coefficient bounds are supplied on the two
primitive fields before building either matrix. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 21000000 in
theorem exists_piolaActualFiniteFixedSobolev_bound_of_spatialSlices :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ)
      {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
      (hw : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < lagrangianMass X ρ z),
    let J := velocityJacobian v ∘ flowLift X
    let k := b ∘ flowLift X
    let A (z : SpaceTime) := spatialOperatorEntries (massScaledFlowJacobian X ρ z-1)
    let L (z : SpaceTime) := spatialOperatorEntries (J z-(J z).adjoint+k z • 1)
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (J z) (k z)
    let dj (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => A (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => L (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => G (t,x))) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => D (t,x))) →
    (∀ l, ContDiffOn ℝ 1 (dj G l) (slabInterior T)) →
    (∀ l, ContDiffOn ℝ 1 (dj D l) (slabInterior T)) →
    ∀ {r m n : ℕ}, 4 ≤ r → r ≤ m → m ≤ n → ∀ {B₀ B₁ Bsup : ℝ},
    0 < B₀ → 0 ≤ B₁ → 0 ≤ Bsup →
    (∀ᵐ t ∂timeMeasure T,
      let h (s : ℕ) (B : ℝ) := ∀ I : List (Fin 3), I.length ≤ s →
        let a := orderedDerivative (I.map axis) (fun x => A (t,x))
        let d := orderedDerivative (I.map axis) (fun x => L (t,x))
        MemLp a 2 (volume : Measure Space) ∧ MemLp d 2 (volume : Measure Space) ∧
          lpNorm a 2 volume ≤ B ∧ lpNorm d 2 volume ≤ B
      h r B₀ ∧ h m B₁) →
    ∀ (G' D' : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : FinitePiolaSpatialCoefficients T n G')
      (hD : FinitePiolaSpatialCoefficients T n D')
      (hGbase : ∀ l : List Space, l.length ≤ r → MemLp (G' l) ∞ (labelSlabMeasure T))
      (hDbase : ∀ l : List Space, l.length ≤ r → MemLp (D' l) ∞ (labelSlabMeasure T)),
    (∀ l, EqOn (G' l) (dj G l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D' l) (dj D l) (slabInterior T : Set SpaceTime)) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ r →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G' (I.map axis) z‖ ≤ Bsup) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ r →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D' (I.map axis) z‖ ≤ Bsup) →
    ∀ (u d₀ d₁ : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo n u →
    (∀ l : List Space, l.length ≤ m → κ*‖u l‖ ≤
      ‖d₀ l-spatialProductCommutator (fun j => piolaSlabProduct (G' j)) u l‖+
      (T/Real.pi)*‖d₁ l-spatialProductCommutator (fun j => piolaSlabProduct (D' j)) u l‖) →
    let B_G := C*((2:ℝ)^r*B₀+1)^2*B₀
    let B_D := C*((2:ℝ)^m*B₀+1)^2*B₁
    let F (s : ℕ) := labelTimeSobolevNorm d₀ s+(T/Real.pi)*labelTimeSobolevNorm d₁ s
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^r*Bsup/κ)
    let S := R₀^(1+2*r)*(F r/κ)
    let C₀ := (1+T/Real.pi)*K*B_G*(6:ℝ)^m
    let C₁ := (1+T/Real.pi)*K*B_D*(2:ℝ)^m*(3:ℝ)^(r+1)
    let R := max 2 (C₀/κ)
    labelTimeSobolevNorm u m ≤ (2:ℝ)^m*(R^(1+2*(m-r))*(S+(F m+C₁*S)/κ)) := by
  obtain ⟨C,hC,hCoeff⟩ := exists_piolaActualCoefficient_budget_of_spatialSlices
  obtain ⟨K,hK,hEstimate⟩ := exists_piolaFiniteFixedOrder_labelSobolev_bound
  refine ⟨C,K,hC,hK,?_⟩
  intro T κ hT hκ X v ρ b hw J k A L G D dj hAs hLs hGs hDs hGw hDw
    r m n hr hrm hmn B₀ B₁ Bsup hB₀ hB₁ hBsup hBudget G' D' hG hD hGbase hDbase hG' hD' hGsup hDsup
    u d₀ d₁ hu hEq B_G B_D F R₀ S C₀ C₁ R
  have hBG : 0 < B_G := by dsimp only [B_G]; positivity
  have hBD : 0 ≤ B_D := by dsimp only [B_D]; positivity
  have hp := hCoeff (T := T) hw hAs hLs hGs hDs hGw hDw hr hrm hB₀ hBudget G' D' hG' hD'
  exact hEstimate hT hκ hr hrm hmn G' D' hG hD hGbase hDbase u d₀ d₁ hu hBG hBD hBsup
    hGsup hDsup hp hEq

end ChaplyginBlowup.Acoustic
