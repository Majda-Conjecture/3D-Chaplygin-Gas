import ChaplyginBlowup.SoundProfileMeanConjugatedForceSup

/-! Put the two actual mean-source estimates in the common weight of
the spatial right inverse and the closed mixed-time estimate. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight

set_option maxHeartbeats 8500000 in
theorem exists_closedMeanSource_conjugatedInverseBudgets_of_integrand :
    ∃ Cs Cd : ℝ, 0 < Cs ∧ 0 < Cd ∧ ∀ {T p a R A r C : ℝ},
    0 < T → 0 < p → |a| ≤ (3:ℝ)/2 → 1 ≤ R → 0 ≤ A → 1 ≤ r → 0 ≤ C →
    ∀ {n : ℕ}, 1 ≤ n → ∀ (b : SpaceTime → Space) (V : ℕ → SoundProfile) (G : SpaceTime → SoundState)
      (m₀ m N o : ℕ),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let F := profileSoundFibre (meanProfileIntegrandWithin S n b V)
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    let W (j i : ℕ) (t : I) := profileSlabTimeWordJet transverseLabelAngleAxis 1 F j t i
    let g (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
    let J (l j : ℕ) (t : I) (x : Space) := orderedWordJet axis (profileSlabTimeSlice T g j t) x l
    let A₀ := max A 33
    let A₁ := A₀+(1+A₀)
    let C₁ := 3*C*(r^o * Real.exp (Cd*(1+A₀)*(1+(o:ℝ))^16))
    let C₂ := max 1 ((Real.sqrt 3)^m*Cs) * (3*C *
      (r^(o+2) * Real.exp (Cd*(1+A₀)*(1+((o+2:ℕ):ℝ))^16)))
    ContDiffOn ℝ ∞ G S → ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (b z) V (z,θ)+
      (inner ℝ (b z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    (∀ (t : I) i, i ≤ m₀ → MemLp (W 0 i t) 2 (μ.prod ν) ∧ lpNorm (W 0 i t) 2 (μ.prod ν) ≤ C*weight (i+o) A r) →
    (∀ (t : I) j, j < N → ∀ i, i+j ≤ m+2 →
      MemLp (W j i t) 2 (μ.prod ν) ∧ lpNorm (W j i t) 2 (μ.prod ν) ≤ C*weight (i+j+o) A r) →
    0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    (∀ (t : I) l, l ≤ m₀ → MemLp (J l 0 t) 2 volume ∧ lpNorm (J l 0 t) 2 volume ≤ C₁*weight l A₁ r) ∧
    ∀ (t : I) j, j < N → ∀ l, l+j ≤ m →
      MemLp (J l j t) 2 volume ∧ lpNorm (J l j t) 2 volume ≤ C₂*weight (l+j) A₁ r ∧
        ∀ x, ‖J l j t x‖ ≤ C₂*weight (l+j) A₁ r := by
  obtain ⟨Cs,hCs,hSup⟩ := exists_closedMeanSource_conjugatedMixedL2Sup_of_integrand
  obtain ⟨Cd,hCd,hCost⟩ := lemma_3_4
  refine ⟨Cs,Cd,hCs,hCd,?_⟩
  intro T p a R A r C hT hp ha hR hA hr hC n hn b V G m₀ m N o I S O χ μ F ν W g J A₀ A₁ C₁ C₂ hG hb hV hSource hZero hMixed
  have hA₀ : 0 ≤ A₀ := hA.trans (le_max_left _ _)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by
    dsimp only [C₂]
    apply mul_nonneg (zero_le_one.trans (le_max_left _ _))
    positivity
  have hShift (l d : ℕ) : weight (l+d) A₀ r ≤
      (r^d*Real.exp (Cd*(1+A₀)*(1+(d:ℝ))^16))*weight l A₁ r := by
    have h := hCost l d A₀ 0 r 1 hA₀ le_rfl hr zero_lt_one le_rfl
    simpa only [zero_mul,Real.exp_zero,one_mul,add_zero,inv_one,one_pow,mul_one,A₁] using h.1
  refine ⟨hC₁,hC₂,?_,?_⟩
  · intro t l hl
    have h := closedMeanSource_conjugatedMixedL2_of_integrand hT hp ha hR hA hr hC hn
      (b := b) (V := V) (G := G) 0 l o t hG hb hV hSource
      (fun i hi => by simpa only [Nat.add_zero] using hZero t i (hi.trans hl))
    refine ⟨h.1,h.2.trans ?_⟩
    simpa only [Nat.add_zero,C₁,mul_assoc] using
      mul_le_mul_of_nonneg_left (hShift l o) (show 0 ≤ 3*C by positivity)
  · intro t j hj l hl
    have h := hSup hT hp ha hR hA hr hC hn b V G j l o m (by omega) t hG hb hV hSource
      (fun i hi => hMixed t j hj i (by omega))
    have hBound : max 1 ((Real.sqrt 3)^m*Cs)*(3*C*weight (l+2+j+o) A₀ r) ≤ C₂*weight (l+j) A₁ r := by
      rw [show l+2+j+o = l+j+(o+2) by omega]
      simpa only [C₂,mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hShift (l+j) (o+2)) (show 0 ≤ 3*C by positivity))
        (zero_le_one.trans (le_max_left _ _))
    exact ⟨h.1,h.2.1.trans hBound,fun x => (h.2.2 x).trans hBound⟩

end ChaplyginBlowup.Acoustic
