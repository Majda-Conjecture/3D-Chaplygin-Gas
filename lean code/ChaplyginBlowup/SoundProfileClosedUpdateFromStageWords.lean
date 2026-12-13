import ChaplyginBlowup.SoundProfileQuantitativeClosedUpdate
import ChaplyginBlowup.SoundProfileUniformAcousticStageInput

/-! Close the actual acoustic substep from the retained mixed words,
with the remainder, quadratic terms and profile update on one slab. -/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxHeartbeats 28500000 in
theorem exists_quantitative_closedProfileUpdate_with_cost_of_stageWords :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w Rw A r θ H d C Bphase : ℝ} {n N q : ℕ} (hT : 0 < T) (hn : 2 ≤ n) (hN : n < N)
      (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ Bphase)
      {K : Set Space} (hK : IsCompact K) (v b X Y : SpaceTime → Space) (c φ : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (J : ℕ → ℝ) (hJ : J 0 ≤ H)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (R : SoundProfile) (κ : SpaceTime × ℝ → Space)
      (a : SpaceTime → Space) (f fθ : SpaceTime × ℝ → ℝ) (amp : Icc (0:ℝ) T → ℝ)
      (Cz Bword : ℕ → ℝ) (CV DM H₂ H₀ : ℕ → ℕ → ℝ) (P₂ P₀ K₂ K₀ : ℕ → ℝ),
    let p := 2*Real.pi
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ω₀ := O ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let V₀ := Function.update V n (U n)
    let W := V n
    let B (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    let F (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(W w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(U n w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let G := closedProfileKnownForcing T n b V₀
    let read (w : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) w+
      (G w-averageOf p (fun θ => G (w.1,θ)))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ φ S →
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ t ∈ I, ∀ x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ K, c (t,X (t,y)) ≠ 0 ∧ b (t,X (t,y)) ≠ 0) →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => U i (z,θ)) p) →
    (∀ i ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ y ∉ K, ∀ θ, U i ((t,X (t,y)),θ) = 0) →
    (∀ z ∈ S, averageOf p (fun θ => U n (z,θ)) = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F₀ (z,θ))) →
    EqOn R (fun w => profileLinearized Z W w+F w) Ω₀ →
    (∀ z ∈ S, Function.Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) →
    (∀ w ∈ Ω, ⟪b w.1,κ w⟫ = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      materialDerivative v (fun x => κ (x,θ)) z =
        amplitudeRhs (velocityJacobian v z) (b z) (κ (z,θ))-phaseTransverse (b z) (R (z,θ)).fst) →
    EqOn b (spatialGradient φ) O → EqOn (materialDerivative v φ) 0 O →
    (∀ z ∈ O, ⟪b z,a z⟫ = 0) →
    (∀ w ∈ Ω₀, V₀ 1 w = (f w • a w.1,0)) →
    (∀ w ∈ Ω₀, profileAngleDerivative (V₀ 1) w = (fθ w • a w.1,0)) →
    (∀ k < n, EqOn (soundProfileCoefficient N k Z φ V₀) 0 Ω₀) →
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) q 0 A' r J →
    ProfileTotalJetBound T c q 0 A' r (fun _ => C) → ProfileTotalJetBound T b q 0 A' r (fun _ => Bphase) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    let earlier := Finset.Icc 1 (n-1)
    let direction := transverseLabelAngleAxis
    let Jword (f : SoundProfile) (t : I) (j l : ℕ) :=
      profileSlabTimeWordJet direction (amp t)⁻¹ (profileSoundFibre f) j t l
    let Jκ (t : I) (j l : ℕ) := profileSlabTimeWordJet direction (amp t)⁻¹
      (fun z => κ ((z.1,z.2.1),z.2.2)) j t l
    let μ₂ := profileCylinderMeasure w Rw
    let μ₀ := profileCylinderMeasure 0 Rw
    (∀ j ≤ q, 0 ≤ Cz j ∧ 0 ≤ Bword j ∧ 0 ≤ P₂ j ∧ 0 ≤ P₀ j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ i ∈ earlier, ∀ j ≤ q, 0 ≤ CV i j ∧ 0 ≤ DM i j ∧ 0 ≤ H₂ i j ∧ 0 ≤ H₀ i j) →
    (∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x l‖ ≤ Cz j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤ Bword j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤ CV i j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x l‖ ≤ DM i j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ q → ∀ l,
      MemLp (Jword (U i) t j l) 2 μ₂ ∧ lpNorm (Jword (U i) t j l) 2 μ₂ ≤ H₂ i j*weight (l+j) A r ∧
      MemLp (Jword (U i) t j l) ∞ μ₀ ∧ lpNorm (Jword (U i) t j l) ∞ μ₀ ≤ H₀ i j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ q+1 → ∀ l,
      MemLp (Jword (U n) t j l) 2 μ₂ ∧ lpNorm (Jword (U n) t j l) 2 μ₂ ≤ P₂ j*weight (l+j) A r ∧
      MemLp (Jword (U n) t j l) ∞ μ₀ ∧ lpNorm (Jword (U n) t j l) ∞ μ₀ ≤ P₀ j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ q → ∀ l,
      MemLp (Jκ t j l) 2 μ₂ ∧ lpNorm (Jκ t j l) 2 μ₂ ≤ K₂ j*weight (l+j) A r ∧
      MemLp (Jκ t j l) ∞ μ₀ ∧ lpNorm (Jκ t j l) ∞ μ₀ ≤ K₀ j*weight (l+j) A r) →
    let L₂ := closedAcousticInputUniformWordCap n q Cz Bword CV DM H₂ P₂ K₂
    let L₀ := closedAcousticInputUniformWordCap n q Cz Bword CV DM H₀ P₀ K₀
    let budget := closedLongitudinalStepArrayBudget Cs A r θ H d C Bphase L₂ L₀ m₀
    ∃ R' : SoundProfile, ∃ D rP : ℝ,
      let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
      let Vnext := Function.update (Function.update V₀ n (fun z => W z+B z)) (n+1) P
      D = budget.1 ∧ rP = budget.2 ∧ 0 ≤ D ∧ 1 ≤ rP ∧
      ContDiffOn ℝ ∞ R' Ω ∧ EqOn R' (fun z => R z+closedProfileSlowLinearization T Z B z) Ω ∧
      ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
      (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
        ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • b z) ∧
          (-c z) • soundExchange (b z) (deriv (fun η => P (z,η)) β)+R' (z,β) = 0) ∧
      (∀ k ≤ n, EqOn (soundProfileCoefficient N k Z φ Vnext) 0 Ω₀) ∧
      ∀ (t : I) k, k ≤ q → ∀ m,
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre P) k t m
        MemLp J 2 (profileCylinderMeasure w Rw) ∧ lpNorm J 2 (profileCylinderMeasure w Rw) ≤ D*weight (m+k) A' rP ∧
        MemLp J ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm J ∞ (profileCylinderMeasure 0 Rw) ≤ D*weight (m+k) A' rP := by
  obtain ⟨Cs,hCs,hStep⟩ := exists_quantitative_closedProfileUpdate_with_cost_after_transverse
  refine ⟨Cs,hCs,?_⟩
  intro T w Rw A r θ H d C Bphase n N q hT hn hN hA hr hθ hθ₁ hH hd hC hB K hK v b X Y c φ
    m₀ hm₀ hFlow J hJ M U R κ a f fθ amp Cz Bword CV DM H₂ H₀ P₂ P₀ K₂ K₀
    p A' I S O Ω Ω₀ Z V V₀ W Kfield F F₀ G read
    hv hc hb hφ hX hY hR hκ hInv hNz hFamily hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate
    hGrad hTransport hOrth hFirst hFirstθ hCancel hamp hDX hCJ hBJ hPhase hSpeed earlier direction Jword Jκ μ₂ μ₀
    hCosts hEarlierCosts hZWords hbWords hVWords hMWords hEarlierWords hUWords hκWords L₂ L₀ budget
  have hEarlier (i : ℕ) (hi : i ∈ earlier) :
      ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    have h := hFamily i (Finset.mem_Icc.mpr ⟨hl,hr.trans (Nat.sub_le _ _)⟩)
    exact ⟨h.1,h.2.1⟩
  have hCurrent : ContDiffOn ℝ ∞ (U n) Ω :=
    (hFamily n (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)).2.1
  obtain ⟨h₂,h₀,hRaw,hRawWords⟩ := closedProfileAcousticInput_uniformStageWords
    (w := w) (R := Rw) hT (by omega : 1 ≤ n) hA (zero_le_one.trans hr) Z b M U κ q amp
    Cz Bword CV DM H₂ H₀ P₂ P₀ K₂ K₀ (hv.prodMk hc) hb hCurrent hκ hEarlier hCosts hEarlierCosts
    hZWords hbWords hVWords hMWords hEarlierWords hUWords hκWords
  exact hStep hT hn hN hA hr hθ hθ₁ hH hd hC hB h₂ h₀ hK v b X Y c φ hm₀ hFlow J hJ M U R κ a f fθ amp
    hv hc hb hφ hX hY hR hκ hInv hNz hFamily hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate
    hGrad hTransport hOrth hFirst hFirstθ hCancel hamp hDX hCJ hBJ hPhase hSpeed hRaw hRawWords

set_option maxHeartbeats 28500000 in
theorem exists_quantitative_closedProfileUpdate_of_stageWords :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w Rw A r θ H d C Bphase : ℝ} {n N q : ℕ} (hT : 0 < T) (hn : 2 ≤ n) (hN : n < N)
      (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ Bphase)
      {K : Set Space} (hK : IsCompact K) (v b X Y : SpaceTime → Space) (c φ : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (J : ℕ → ℝ) (hJ : J 0 ≤ H)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (R : SoundProfile) (κ : SpaceTime × ℝ → Space)
      (a : SpaceTime → Space) (f fθ : SpaceTime × ℝ → ℝ) (amp : Icc (0:ℝ) T → ℝ)
      (Cz Bword : ℕ → ℝ) (CV DM H₂ H₀ : ℕ → ℕ → ℝ) (P₂ P₀ K₂ K₀ : ℕ → ℝ),
    let p := 2*Real.pi
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ω₀ := O ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let V (i : ℕ) (w : SpaceTime × ℝ) := M i w.1+U i w
    let V₀ := Function.update V n (U n)
    let W := V n
    let B (w : SpaceTime × ℝ) : SoundState := (κ w,0)
    let F (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(W w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (b w.1) V₀ w+
      (⟪b w.1,(U n w).fst⟫ • (profileAngleDerivative (V₀ 1) w).fst,0)
    let G := closedProfileKnownForcing T n b V₀
    let read (w : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) w+
      (G w-averageOf p (fun θ => G (w.1,θ)))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ φ S →
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ t ∈ I, ∀ x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ K, c (t,X (t,y)) ≠ 0 ∧ b (t,X (t,y)) ≠ 0) →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => U i (z,θ)) p) →
    (∀ i ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ y ∉ K, ∀ θ, U i ((t,X (t,y)),θ) = 0) →
    (∀ z ∈ S, averageOf p (fun θ => U n (z,θ)) = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ (M n) z)+soundSpaceOperator (M n z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => F₀ (z,θ))) →
    EqOn R (fun w => profileLinearized Z W w+F w) Ω₀ →
    (∀ z ∈ S, Function.Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) →
    (∀ w ∈ Ω, ⟪b w.1,κ w⟫ = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, κ ((t,X (t,y)),θ) = 0) →
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
      materialDerivative v (fun x => κ (x,θ)) z =
        amplitudeRhs (velocityJacobian v z) (b z) (κ (z,θ))-phaseTransverse (b z) (R (z,θ)).fst) →
    EqOn b (spatialGradient φ) O → EqOn (materialDerivative v φ) 0 O →
    (∀ z ∈ O, ⟪b z,a z⟫ = 0) →
    (∀ w ∈ Ω₀, V₀ 1 w = (f w • a w.1,0)) →
    (∀ w ∈ Ω₀, profileAngleDerivative (V₀ 1) w = (fθ w • a w.1,0)) →
    (∀ k < n, EqOn (soundProfileCoefficient N k Z φ V₀) 0 Ω₀) →
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) q 0 A' r J →
    ProfileTotalJetBound T c q 0 A' r (fun _ => C) → ProfileTotalJetBound T b q 0 A' r (fun _ => Bphase) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    let earlier := Finset.Icc 1 (n-1)
    let direction := transverseLabelAngleAxis
    let Jword (f : SoundProfile) (t : I) (j l : ℕ) :=
      profileSlabTimeWordJet direction (amp t)⁻¹ (profileSoundFibre f) j t l
    let Jκ (t : I) (j l : ℕ) := profileSlabTimeWordJet direction (amp t)⁻¹
      (fun z => κ ((z.1,z.2.1),z.2.2)) j t l
    let μ₂ := profileCylinderMeasure w Rw
    let μ₀ := profileCylinderMeasure 0 Rw
    (∀ j ≤ q, 0 ≤ Cz j ∧ 0 ≤ Bword j ∧ 0 ≤ P₂ j ∧ 0 ≤ P₀ j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ i ∈ earlier, ∀ j ≤ q, 0 ≤ CV i j ∧ 0 ≤ DM i j ∧ 0 ≤ H₂ i j ∧ 0 ≤ H₀ i j) →
    (∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x l‖ ≤ Cz j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profilePhaseDirection b) j t) x l‖ ≤ Bword j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x l‖ ≤ CV i j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ q → ∀ l x,
      ‖orderedWordJet direction (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x l‖ ≤ DM i j*weight (l+j) A r) →
    (∀ i ∈ earlier, ∀ (t : I) j, j ≤ q → ∀ l,
      MemLp (Jword (U i) t j l) 2 μ₂ ∧ lpNorm (Jword (U i) t j l) 2 μ₂ ≤ H₂ i j*weight (l+j) A r ∧
      MemLp (Jword (U i) t j l) ∞ μ₀ ∧ lpNorm (Jword (U i) t j l) ∞ μ₀ ≤ H₀ i j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ q+1 → ∀ l,
      MemLp (Jword (U n) t j l) 2 μ₂ ∧ lpNorm (Jword (U n) t j l) 2 μ₂ ≤ P₂ j*weight (l+j) A r ∧
      MemLp (Jword (U n) t j l) ∞ μ₀ ∧ lpNorm (Jword (U n) t j l) ∞ μ₀ ≤ P₀ j*weight (l+j) A r) →
    (∀ (t : I) j, j ≤ q → ∀ l,
      MemLp (Jκ t j l) 2 μ₂ ∧ lpNorm (Jκ t j l) 2 μ₂ ≤ K₂ j*weight (l+j) A r ∧
      MemLp (Jκ t j l) ∞ μ₀ ∧ lpNorm (Jκ t j l) ∞ μ₀ ≤ K₀ j*weight (l+j) A r) →
    ∃ R' : SoundProfile, ∃ D rP : ℝ,
      let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
      let Vnext := Function.update (Function.update V₀ n (fun z => W z+B z)) (n+1) P
      0 ≤ D ∧ 1 ≤ rP ∧
      ContDiffOn ℝ ∞ R' Ω ∧ EqOn R' (fun z => R z+closedProfileSlowLinearization T Z B z) Ω ∧
      ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
      (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0 ∧
        ∀ β, (∃ ℓ : ℝ, (P (z,β)).fst = ℓ • b z) ∧
          (-c z) • soundExchange (b z) (deriv (fun η => P (z,η)) β)+R' (z,β) = 0) ∧
      (∀ k ≤ n, EqOn (soundProfileCoefficient N k Z φ Vnext) 0 Ω₀) ∧
      ∀ (t : I) k, k ≤ q → ∀ m,
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre P) k t m
        MemLp J 2 (profileCylinderMeasure w Rw) ∧ lpNorm J 2 (profileCylinderMeasure w Rw) ≤ D*weight (m+k) A' rP ∧
        MemLp J ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm J ∞ (profileCylinderMeasure 0 Rw) ≤ D*weight (m+k) A' rP := by
  obtain ⟨Cs,hCs,hStep⟩ := exists_quantitative_closedProfileUpdate_with_cost_of_stageWords
  refine ⟨Cs,hCs,?_⟩
  intro T w Rw A r θ H d C Bphase n N q hT hn hN hA hr hθ hθ₁ hH hd hC hB K hK v b X Y c φ
    m₀ hm₀ hFlow J hJ M U R κ a f fθ amp Cz Bword CV DM H₂ H₀ P₂ P₀ K₂ K₀
    p A' I S O Ω Ω₀ Z V V₀ W Kfield F F₀ G read
    hv hc hb hφ hX hY hR hκ hInv hNz hFamily hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate
    hGrad hTransport hOrth hFirst hFirstθ hCancel hamp hDX hCJ hBJ hPhase hSpeed earlier direction Jword Jκ μ₂ μ₀
    hCosts hEarlierCosts hZWords hbWords hVWords hMWords hEarlierWords hUWords hκWords
  obtain ⟨R',D,rP,_,_,hData⟩ := hStep hT hn hN hA hr hθ hθ₁ hH hd hC hB hK v b X Y c φ
    hm₀ hFlow J hJ M U R κ a f fθ amp Cz Bword CV DM H₂ H₀ P₂ P₀ K₂ K₀
    hv hc hb hφ hX hY hR hκ hInv hNz hFamily hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate
    hGrad hTransport hOrth hFirst hFirstθ hCancel hamp hDX hCJ hBJ hPhase hSpeed hCosts hEarlierCosts
    hZWords hbWords hVWords hMWords hEarlierWords hUWords hκWords
  exact ⟨R',D,rP,hData⟩

end ChaplyginBlowup.Acoustic
