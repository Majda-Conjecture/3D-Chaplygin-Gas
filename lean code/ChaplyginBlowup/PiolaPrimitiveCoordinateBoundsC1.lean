import ChaplyginBlowup.PiolaLabelNormBounds
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.PiolaCommutatorCoefficientBounds
import ChaplyginBlowup.LagrangianCoefficientSmoothness
import ChaplyginBlowup.PiolaCoefficientPerturbationJets

/-! The Gram and drift estimates needed by the fixed-coordinate velocity
trace follow from the same mass-scaled flow and drift coefficients. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 18000000 in
theorem exists_piolaCoefficient_coordinateL2_bounds_of_primitive_spatialSlices :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ},
    ∀ {b m : ℕ}, 4 ≤ b → b ≤ m → ∀ {A₀ A₁ : ℝ}, 0 < A₀ →
    let I := Icc (0:ℝ) T
    let F := velocityJacobian X
    let w := lagrangianMass X ρ
    let M := massScaledFlowJacobian X ρ
    let J := velocityJacobian v ∘ flowLift X
    let L (z : SpaceTime) := J z-(J z).adjoint+β (flowLift X z) • 1
    let H (z : SpaceTime) := piolaKinetic (w z) (F z)
    let R (z : SpaceTime) := piolaVelocityCoefficient (w z) (F z) (J z) (β (flowLift X z))
    let Raw (t : I) (j : ℕ) (A : ℝ) :=
      CoordinateL2Bound (fun x => spatialOperatorEntries (M (t,x)-1)) j A ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (L (t,x))) j A
    (∀ t ∈ Icc 0 T, ∀ x, 0 < w (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => M (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => L (t,x))) →
    (∀ t, Raw t (b+2) A₀) → (∀ t, Raw t m A₁) →
    let Cost (j : ℕ) (A : ℝ) := K*((2:ℝ)^j*A₀+1)^2*A
    ∀ t : I,
      (CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) (b+2) (Cost (b+2) A₀) ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) (b+2) (Cost (b+2) A₀)) ∧
      (CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) m (Cost m A₁) ∧
        CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) m (Cost m A₁)) := by
  obtain ⟨K_G,hK_G,hGram⟩ := exists_piolaGram_wordLp_bound
  obtain ⟨K_R,hK_R,hDrift⟩ := exists_piolaDrift_wordLp_bound
  let K := K_G+K_R+1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro T X v ρ β b m hb hbm A₀ A₁ hA₀
    I F w M J L H R Raw hw hMs hLs hLow hHigh Cost
  have hCost_nonneg (n : ℕ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ Cost n A := by dsimp only [Cost]; positivity
  have hCoefficients (t : I) {n : ℕ} (hbn : b ≤ n) {A : ℝ} (hA : Raw t n A) :
      CoordinateL2Bound (fun x => spatialOperatorEntries (H (t,x)-1)) n (Cost n A) ∧
      CoordinateL2Bound (fun x => spatialOperatorEntries (R (t,x))) n (Cost n A) := by
    let a (x : Space) := spatialOperatorEntries (M (t,x)-1)
    let d (x : Space) := spatialOperatorEntries (L (t,x))
    have ha : ContDiff ℝ ∞ a := spatialOperatorEntries.contDiff.comp ((hMs t).sub contDiff_const)
    have hd : ContDiff ℝ ∞ d := spatialOperatorEntries.contDiff.comp (hLs t)
    have hw₀ (x : Space) : 0 ≤ w (t,x) := (hw t t.property x).le
    have hAt : Raw t b A₀ := ⟨fun l hl => (hLow t).1 l (by omega),
      fun l hl => (hLow t).2 l (by omega)⟩
    have hBoth {j : ℕ} {S : ℝ} (hS : Raw t j S) (l : List (Fin 3)) (hl : l.length ≤ j) :
        let aj := orderedDerivative (l.map axis) a
        let dj := orderedDerivative (l.map axis) d
        MemLp aj 2 (volume : Measure Space) ∧ MemLp dj 2 (volume : Measure Space) ∧
          lpNorm aj 2 volume ≤ S ∧ lpNorm dj 2 volume ≤ S :=
      ⟨(hS.1 l hl).1,(hS.2 l hl).1,(hS.1 l hl).2,(hS.2 l hl).2⟩
    have hApos : 0 ≤ A := lpNorm_nonneg.trans (hA.1 [] (by simp)).2
    let W := (2:ℝ)^n*A₀+1
    have hW : 1 ≤ W := le_add_of_nonneg_left (by positivity)
    have hW₂ : W ≤ W^2 := by nlinarith only [hW,mul_nonneg (sub_nonneg.mpr hW) (zero_le_one.trans hW)]
    have hK₁ : K_G ≤ K := by dsimp only [K]; linarith only [hK_R]
    have hK₂ : K_R ≤ K := by dsimp only [K]; linarith only [hK_G]
    have hG' := hGram (fun x => F (t,x)) (fun x => w (t,x)) hw₀ ha hb hbn hA₀ hAt.1 hA.1
    have hD' := hDrift (fun x => F (t,x)) (fun x => J (t,x)) (fun x => w (t,x))
      (fun x => β (flowLift X (t,x))) hw₀ ha hd hb hbn hA₀ (hBoth hAt) (hBoth hA)
    exact ⟨fun l hl => ⟨(hG' l hl).1,(hG' l hl).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hK₁ hW₂ (zero_le_one.trans hW) hK.le) hApos)⟩,
      fun l hl => ⟨(hD' l hl).1,(hD' l hl).2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₂ (sq_nonneg W)) hApos)⟩⟩
  exact fun t => ⟨hCoefficients t (by omega) (hLow t),hCoefficients t hbm (hHigh t)⟩

end ChaplyginBlowup.Acoustic
