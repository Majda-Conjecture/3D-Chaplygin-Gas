import ChaplyginBlowup.PiolaActualCoefficientBudget
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! Use the actual Gram and drift matrices in the fixed-label
Sobolev estimate. The coefficient bounds are supplied on the two
primitive fields before building either matrix. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 21000000 in
theorem exists_piolaActualFixedSobolev_bound :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ)
      {O V : Set SpaceTime} (hO : IsOpen O) (hV : IsOpen V)
      (hS : (slabInterior T : Set SpaceTime) ⊆ O)
      {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
      (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v V)
      (hρ : ContDiffOn ℝ ∞ ρ V) (hb : ContDiffOn ℝ ∞ b V)
      (hMap : MapsTo (flowLift X) O V) (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z),
    let J := velocityJacobian v ∘ flowLift X
    let k := b ∘ flowLift X
    let A (z : SpaceTime) := spatialOperatorEntries (massScaledFlowJacobian X ρ z-1)
    let L (z : SpaceTime) := spatialOperatorEntries (J z-(J z).adjoint+k z • 1)
    let G (z : SpaceTime) := piolaKinetic (lagrangianMass X ρ z) (velocityJacobian X z)
    let D (z : SpaceTime) := piolaVelocityCoefficient (lagrangianMass X ρ z)
      (velocityJacobian X z) (J z) (k z)
    let dj (F : SpaceTime → Space →L[ℝ] Space) (l : List Space) :=
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) F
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
      (hG : ∀ l : List Space, l.length ≤ n → MemLp (G' l) ∞ (labelSlabMeasure T))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D' l) ∞ (labelSlabMeasure T)),
    (∀ l, EqOn (G' l) (dj G l) (slabInterior T : Set SpaceTime)) →
    (∀ l, EqOn (D' l) (dj D l) (slabInterior T : Set SpaceTime)) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ r →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G' (I.map axis) z‖ ≤ Bsup) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ r →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D' (I.map axis) z‖ ≤ Bsup) →
    ∀ (u d₀ d₁ : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo n u →
    (∀ l : List Space, l.length ≤ m → κ*‖u l‖ ≤
      ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
      (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖) →
    let B_G := C*((2:ℝ)^r*B₀+1)^2*B₀
    let B_D := C*((2:ℝ)^m*B₀+1)^2*B₁
    let F (s : ℕ) := labelTimeSobolevNorm d₀ s+(T/Real.pi)*labelTimeSobolevNorm d₁ s
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^r*Bsup/κ)
    let S := R₀^(1+2*r)*(F r/κ)
    let C₀ := (1+T/Real.pi)*K*B_G*(6:ℝ)^m
    let C₁ := (1+T/Real.pi)*K*B_D*(2:ℝ)^m*(3:ℝ)^(r+1)
    let R := max 2 (C₀/κ)
    labelTimeSobolevNorm u m ≤ (2:ℝ)^m*(R^(1+2*(m-r))*(S+(F m+C₁*S)/κ)) := by
  obtain ⟨C,hC,hCoeff⟩ := exists_piolaActualCoefficient_budget
  obtain ⟨K,hK,hEstimate⟩ := exists_piolaFixedOrder_labelSobolev_bound
  refine ⟨C,K,hC,hK,?_⟩
  intro T κ hT hκ O V hO hV hS X v ρ b hX hv hρ hb hMap hw J k A L G D dj
    r m n hr hrm hmn B₀ B₁ Bsup hB₀ hB₁ hBsup hBudget G' D' hG hD hG' hD' hGsup hDsup
    u d₀ d₁ hu hEq B_G B_D F R₀ S C₀ C₁ R
  have hBG : 0 < B_G := by dsimp only [B_G]; positivity
  have hBD : 0 ≤ B_D := by dsimp only [B_D]; positivity
  have hp := hCoeff (T := T) hO hV hS hX hv hρ hb hMap hw hr hrm hB₀ hBudget G' D' hG' hD'
  exact hEstimate hT hκ hr hrm hmn G' D' hG hD u d₀ d₁ hu hBG hBD hBsup
    hGsup hDsup hp hEq

end ChaplyginBlowup.Acoustic
