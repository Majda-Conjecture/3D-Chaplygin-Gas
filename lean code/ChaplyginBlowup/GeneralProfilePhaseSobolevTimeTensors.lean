import ChaplyginBlowup.GeneralProfilePhaseSobolevGraphs

/-! The extra strong-continuity slice can be paid on the same cylinder
as the quantitative time layers. Its separately supplied estimate
does not enter the final norm of the scaled graph. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight
open Sobolev (angularFourierFactor)

set_option maxHeartbeats 10000000 in
theorem exists_scaledSlabSobolevGraphs_of_periodicPhase_timeTensors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {T p A H Hplus R G D freq : ℝ} (hT : 0 < T) (hp : 0 < p) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hHplus : 0 ≤ Hplus) (hR : 1 ≤ R) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hf : 1 ≤ freq) (q : ℕ) (φ : SpaceTime → ℝ) (F : SpaceTime × ℝ → E) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let U := F ∘ phaseGraph freq φ
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    let A' := (2:ℝ)^15*A
    let C := Real.sqrt (2/p+2*p)*(H*R*Real.exp A')
    let Q := max 1 (G*(D*(4*R)+2)*Real.exp A')
    let P (i : ℕ) := ((phaseScaledTimeOperatorWithin S freq⁻¹ φ)^[i]) F
    let J (i : ℕ) (t : I) (n : ℕ) := iteratedFDeriv ℝ n (fun y : Space × ℝ => P i ((t,y.1),y.2))
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p) →
    (∀ (t : I) n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n A G) →
    (∀ i ≤ q, ∀ (t : I) n, eLpNorm (J i t n) 2 ν ≤ ENNReal.ofReal (H*weight n A R)) →
    (∀ (t : I) n, eLpNorm (J (q+1) t n) 2 ν ≤ ENNReal.ofReal (Hplus*weight n A R)) →
    ∃ states : ∀ j, scaledSlabSobolevGraph E hT.le (zero_lt_one.trans_le hf) q j,
      (∀ j (t : I), (scaledSlabSobolevValue (K := E) hT.le (zero_lt_one.trans_le hf) q j t (states j) :
        Space → E) =ᵐ[volume] fun x => U (t,x)) ∧
      ∀ j, ‖states j‖ ≤ angularFourierFactor*(2:ℝ)^j*(C*weight j A' Q) := by
  intro I S Ω U ν A' C Q P J hφ hF hPer hPhase hNorm hPlus
  let Cplus := Real.sqrt (2/p+2*p)*(Hplus*R*Real.exp A')
  let Q₀ := G*(D*(4*R)+2)*Real.exp A'
  let M (m : ℕ) := freq^(q+1+m)*(Cplus*weight m A' Q₀)
  have hM (m : ℕ) : 0 ≤ M m := by
    dsimp only [M,Cplus,Q₀,weight]
    have := zero_le_one.trans hR
    have := zero_le_one.trans hf
    positivity
  apply exists_scaledSlabSobolevGraphs_of_periodicPhase hT hp hA hH hR hG hD hf q φ F
    hφ hF hPer hPhase hNorm M hM
  intro t m
  exact profilePhaseGraph_closedPhysicalSlice_spatialJets_l2 hT hp hA hHplus hR hG hD hf
    φ F t (q+1) m hφ hF hPer (hPhase t) (hPlus t)

end ChaplyginBlowup.Acoustic
