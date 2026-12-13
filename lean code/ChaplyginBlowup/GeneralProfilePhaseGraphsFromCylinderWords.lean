import ChaplyginBlowup.GeneralProfilePhaseSobolevTimeTensors
import ChaplyginBlowup.ProfileCylinderGraphTimeBudget

/-! From actual measured cylinder words to the original scaled graph.
The radial weight belongs to the field whose physical readout is stored
in every graph order. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight
open Sobolev (angularFourierFactor)

set_option maxHeartbeats 13500000 in
/-- Construct the physical graph, with independent allowances for the
membership-only highest input rate. The bound on the graph itself
uses only the ordinary time rates through grade `q`. -/
theorem exists_scaledSlabSobolevGraphs_of_weightedCylinderWords
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {T freq a R A r C H Cplus Hplus G D : ℝ} (hT : 0 < T) (hf : 1 ≤ freq)
    (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hA : 0 ≤ A) (hr : 1 ≤ r)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hCplus : 0 ≤ Cplus) (hHplus : 0 ≤ Hplus)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (φ : SpaceTime → ℝ) (F : SpaceTime × ℝ → E) (q o : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let ψ (z : ℝ × (Space × ℝ)) := fderivWithin ℝ φ S (z.1,z.2.1) (1,0)
    let W (z : SpaceTime × ℝ) := conjugatingWeight a R z.1.2 • F z
    let Gph := W ∘ phaseGraph freq φ
    let A₀ := max A 33
    let r₀ := 6*r
    let A₁ := A₀+(1+A₀)
    let A₂ := (2:ℝ)^15*A₁
    let B := 1+3*((q:ℝ)+1)*‖(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖*C
    let H₁ := B^q*(3*H)*r₀^(q+o)*
      Real.exp (Angle.phaseTraceShiftConstant*(1+A₀)*(1+((q+o:ℕ):ℝ))^16)
    let p : ℝ := 2*Real.pi
    let R₁ := 4*r₀
    let L := max 1 (G*(D*(4*R₁)+2)*Real.exp A₂)
    let H₂ := angularFourierFactor*(Real.sqrt (2/p+2*p)*(H₁*R₁*Real.exp A₂))
    let J (j : ℕ) (t : I) (l : ℕ) := profileSlabTimeWordJet d 1 (cylinderProfile F) j t l
    let μ := profileCylinderMeasure a R
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p) →
    (∀ (t : I) n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n A G) →
    (∀ (t : I) j, j < q → ∀ l x,
      ‖orderedWordJet d (profileSlabTimeSlice T ψ j t) x l‖ ≤ C*weight (l+j) A r) →
    (∀ (t : I) l x, ‖orderedWordJet d (profileSlabTimeSlice T ψ q t) x l‖ ≤ Cplus*weight (l+q) A r) →
    (∀ (t : I) j, j ≤ q → ∀ l, MemLp (J j t l) 2 μ ∧ lpNorm (J j t l) 2 μ ≤ H*weight (l+j+o) A r) →
    (∀ (t : I) l, MemLp (J (q+1) t l) 2 μ ∧ lpNorm (J (q+1) t l) 2 μ ≤ Hplus*weight (l+(q+1)+o) A r) →
    ∃ states : ∀ j, scaledSlabSobolevGraph E hT.le (zero_lt_one.trans_le hf) q j,
      (∀ j (t : I), (scaledSlabSobolevValue (K := E) hT.le (zero_lt_one.trans_le hf) q j t (states j) :
        Space → E) =ᵐ[volume] fun x => Gph (t,x)) ∧
      ∀ j, ‖states j‖ ≤ H₂*(2:ℝ)^j*weight j A₂ L := by
  intro I S Ω d ψ W Gph A₀ r₀ A₁ A₂ B H₁ p R₁ L H₂ J μ hφ hF hPer hPhase hψ hψplus hWord hWordplus
  obtain ⟨hH₁,hW,hLow⟩ := phaseScaledTimeOperatorWithin_weightedTensor_le hT hf ha hR hA hr hC hH
    φ F q o hφ hF hψ hWord
  let C' := max C Cplus
  let H' := max H Hplus
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  have hH' : 0 ≤ H' := hH.trans (le_max_left _ _)
  have hψ' (t : I) (j : ℕ) (hj : j < q+1) (l : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet d (profileSlabTimeSlice T ψ j t) x l‖ ≤ C'*weight (l+j) A r := by
    by_cases h : j < q
    · exact (hψ t j h l x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold weight; positivity))
    · have he : j = q := by omega
      subst j
      exact (hψplus t l x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold weight; positivity))
  have hWord' (t : I) (j : ℕ) (hj : j ≤ q+1) (l : ℕ) :
      MemLp (J j t l) 2 μ ∧ lpNorm (J j t l) 2 μ ≤ H'*weight (l+j+o) A r := by
    by_cases h : j ≤ q
    · have hw := hWord t j h l
      exact ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold weight; positivity))⟩
    · have he : j = q+1 := by omega
      subst j
      have hw := hWordplus t l
      exact ⟨hw.1,hw.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold weight; positivity))⟩
  obtain ⟨hHplus',_,hAux⟩ := phaseScaledTimeOperatorWithin_weightedTensor_le hT hf ha hR hA hr hC' hH'
    φ F (q+1) o hφ hF hψ' hWord'
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁,A₀]; positivity
  have hAA : A ≤ A₁ := (le_max_left _ _).trans (by
    have h₀ : 0 ≤ A₀ := hA.trans (le_max_left _ _)
    dsimp only [A₁]
    linarith)
  have hR₁ : 1 ≤ R₁ := by dsimp only [R₁,r₀]; linarith
  have hp : 0 < p := by dsimp only [p]; positivity
  have hφ' (t : I) (n : ℕ) (hn : 0 < n) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n A₁ G := by
    refine (hPhase t n hn x).trans (mul_le_mul_of_nonneg_left ?_ hD)
    unfold weight
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAA (by positivity))) (by positivity)
  have hPer' (z : SpaceTime) (hz : z ∈ S) :
      Function.Periodic (fun θ => W (z,θ)) p := fun θ =>
    congrArg (conjugatingWeight a R z.2 • ·) (hPer z hz θ)
  obtain ⟨U,hRep,hBound⟩ := exists_scaledSlabSobolevGraphs_of_periodicPhase_timeTensors
    hT hp hA₁ hH₁ hHplus' hR₁ hG hD hf q φ W hφ hW hPer' hφ' hLow (hAux (q+1) le_rfl)
  refine ⟨U,hRep,fun j => (hBound j).trans_eq ?_⟩
  dsimp only [H₂]
  ring

end ChaplyginBlowup.Acoustic
