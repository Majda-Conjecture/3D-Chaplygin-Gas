import ChaplyginBlowup.SoundProfileFiniteReflection

/-! Start the actual prescribed finite recursion with the leading wave
and its literal acoustic primitive, at their retained closed time grades. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray Angle DerivativeWeight

set_option maxRecDepth 12000 in
set_option maxHeartbeats 45000000 in
theorem exists_actualFirstSoundProfilePrefix_with_cost :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w R A r θ H d C B : ℝ} {N : ℕ}
      (_ : 0 < T) (_ : 0 ≤ A) (_ : 1 ≤ r) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 0 ≤ H) (_ : 0 < d) (_ : 0 ≤ C) (_ : 0 ≤ B)
      {K : Set Space} (_ : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (_ : m₀ ≠ 0) (_ : ClosedSlabFlowRegularity T X v) (FlowCost : ℕ → ℝ)
      (_ : FlowCost 0 ≤ H)
      (a : SpaceTime → Space) (f : ℝ → ℝ) (_ : ContDiff ℝ ∞ f)
      (_ : Function.Periodic f (2*Real.pi)) (_ : averageOf (2*Real.pi) f = 0)
      (Cz K₂ K₀ : ℕ → ℝ) (amp : Icc (0:ℝ) T → ℝ)
      (φ : SpaceTime → ℝ) (_ : 2 ≤ N),
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let p := 2*Real.pi
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R' (z : SpaceTime × ℝ) :=
      profileAcousticPhaseProjection (b z.1) (closedProfileAcousticTransverseInput T Z κ z)
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A' r FlowCost →
    ProfileTotalJetBound T c (N+1) 0 A' r (fun _ => C) → ProfileTotalJetBound T b (N+1) 0 A' r (fun _ => B) →
    ContinuousOn Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∉ K, a (t,X (t,y)) = 0) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    (∀ j ≤ N+1, 0 ≤ Cz j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ (t : I) j, j ≤ N+1 → ∀ m x, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x m‖ ≤ Cz j*weight (m+j) A r) →
    (∀ (t : I) j, j ≤ N+1 → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
        (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
      MemLp J 2 (profileCylinderMeasure w R) ∧ lpNorm J 2 (profileCylinderMeasure w R) ≤ K₂ j*weight (m+j) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ K₀ j*weight (m+j) A r) →
    let K₁ (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    ContDiffOn ℝ ∞ φ S → EqOn b (spatialGradient φ) (Ioo (0:ℝ) T ×ˢ univ) →
    (∀ z ∈ S, c z ≠ 0 ∧ b z ≠ 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ, materialDerivative v φ z = 0 ∧ ⟪b z,a z⟫ = 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ,
      materialDerivative v a z = Ray.amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) →
    let budget := closedLongitudinalStepArrayBudget Cs A r θ H d C B
      (closedFirstAcousticDriveWordCap (N+1) Cz K₂) (closedFirstAcousticDriveWordCap (N+1) Cz K₀) m₀
    ∃ (DP rP : ℝ) (P₀ : ClosedSoundProfilePrefix T w R N 2 X b K Z φ amp K₁),
      DP = budget.1 ∧ rP = budget.2 ∧ P₀.A = A' ∧ P₀.r = max r rP ∧
      P₀.mean = 0 ∧ P₀.oscillation 2 = P ∧ P₀.meanCap = 0 ∧
      P₀.oscillationCap = (fun i j => if i=1 then max 0 (max (K₂ j) (K₀ j)) else max 0 DP) ∧
      (Function.Odd f →
        (∀ (t : I) x, v (t,-x) = -v (t,x) ∧ c (t,-x) = c (t,x) ∧
          b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x)) →
        ∀ i ∈ Finset.Icc 1 2, ∀ z ∈ Ω,
          P₀.mean i (soundSpaceReflect z.1)+P₀.oscillation i (soundProfileInputReflect z) =
            soundStateReflect (P₀.mean i z.1+P₀.oscillation i z)) := by
  obtain ⟨Cs,hCs,hFirst⟩ := exists_actualFirstProfileStage_with_cost_of_leadingWords
  refine ⟨Cs,hCs,?_⟩
  intro T w R A r θ H d C B N hT hA hr hθ hθ₁ hH hd hC hB K hK X Y v b c m₀ hm₀ hFlow FlowCost hFlowCost
    a f hf hPer hf₀ Cz K₂ K₀ amp φ hN A' I S Ω p Z κ R' P hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
    hCosts hZWords hκWords K₁ hφ hGrad hNz hTrans hAmpRate hForward budget
  obtain ⟨V,ell,σ,DP,rP,hDPcost,hrPcost,hDP,hrP,hV₁,hV₂,hEll,hσ,hPolar,hProfiles,_,hCancel,hWords⟩ :=
    hFirst (N := N+1) hT hA hr hθ hθ₁ hH hd hC hB hK c hm₀ hFlow FlowCost hFlowCost
      a f hf hPer hf₀ Cz K₂ K₀ amp φ (show 1 < N from hN) hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp
      hPhase hSpeed hCosts hZWords hκWords hφ hGrad hNz hTrans hAmpRate hForward
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hr' : 1 ≤ max r rP := hr.trans (le_max_left _ _)
  let C₁ (j : ℕ) := max (K₂ j) (K₀ j)
  let C₂ (_ : ℕ) := DP
  have hB₁ : ClosedProfileCylinderBounds T w R A' (max r rP) (N+1) amp (V 1) C₁ := by
    intro t j hj m
    obtain ⟨h₂,b₂,h₀,b₀,_⟩ := hWords t j hj m
    exact ⟨h₂,b₂,h₀,b₀⟩
  have hB₂ : ClosedProfileCylinderBounds T w R A' (max r rP) (N+1) amp (V 2) C₂ := by
    intro t j hj m
    exact (hWords t j hj m).2.2.2.2
  obtain ⟨P₀,hM,hV,hAeq,hReq,hMC,hOC⟩ := closedSoundProfilePrefix_of_firstProfiles_with_cost hN hA' hr' X b K Z φ amp
    K₁ V C₁ C₂ hV₁ hProfiles ⟨ell,σ,hEll,hσ,hPolar⟩ hCancel hB₁ hB₂
  have hSecond : P₀.oscillation 2 = P := (congrFun hV 2).trans hV₂
  refine ⟨DP,rP,P₀,hDPcost,hrPcost,hAeq,hReq,hM,hSecond,hMC,hOC,?_⟩
  intro hOdd hReflect
  exact ClosedSoundProfilePrefix.firstProfiles_reflect hf hPer hf₀ hOdd P₀ hM hSecond hv hc ha hReflect


set_option maxRecDepth 10000 in
set_option maxHeartbeats 17000000 in
theorem exists_actualFirstSoundProfilePrefix :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w R A r θ H d C B : ℝ} {N : ℕ}
      (_ : 0 < T) (_ : 0 ≤ A) (_ : 1 ≤ r) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 0 ≤ H) (_ : 0 < d) (_ : 0 ≤ C) (_ : 0 ≤ B)
      {K : Set Space} (_ : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (_ : m₀ ≠ 0) (_ : ClosedSlabFlowRegularity T X v) (FlowCost : ℕ → ℝ)
      (_ : FlowCost 0 ≤ H)
      (a : SpaceTime → Space) (f : ℝ → ℝ) (_ : ContDiff ℝ ∞ f)
      (_ : Function.Periodic f (2*Real.pi)) (_ : averageOf (2*Real.pi) f = 0)
      (Cz K₂ K₀ : ℕ → ℝ) (amp : Icc (0:ℝ) T → ℝ)
      (φ : SpaceTime → ℝ) (_ : 2 ≤ N),
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let p := 2*Real.pi
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R' (z : SpaceTime × ℝ) :=
      profileAcousticPhaseProjection (b z.1) (closedProfileAcousticTransverseInput T Z κ z)
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A' r FlowCost →
    ProfileTotalJetBound T c (N+1) 0 A' r (fun _ => C) → ProfileTotalJetBound T b (N+1) 0 A' r (fun _ => B) →
    ContinuousOn Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∉ K, a (t,X (t,y)) = 0) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    (∀ j ≤ N+1, 0 ≤ Cz j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ (t : I) j, j ≤ N+1 → ∀ m x, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x m‖ ≤ Cz j*weight (m+j) A r) →
    (∀ (t : I) j, j ≤ N+1 → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
        (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
      MemLp J 2 (profileCylinderMeasure w R) ∧ lpNorm J 2 (profileCylinderMeasure w R) ≤ K₂ j*weight (m+j) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ K₀ j*weight (m+j) A r) →
    let K₁ (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    ContDiffOn ℝ ∞ φ S → EqOn b (spatialGradient φ) (Ioo (0:ℝ) T ×ˢ univ) →
    (∀ z ∈ S, c z ≠ 0 ∧ b z ≠ 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ, materialDerivative v φ z = 0 ∧ ⟪b z,a z⟫ = 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ,
      materialDerivative v a z = Ray.amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) →
    let budget := closedLongitudinalStepArrayBudget Cs A r θ H d C B
      (closedFirstAcousticDriveWordCap (N+1) Cz K₂) (closedFirstAcousticDriveWordCap (N+1) Cz K₀) m₀
    ∃ (DP rP : ℝ) (P₀ : ClosedSoundProfilePrefix T w R N 2 X b K Z φ amp K₁),
      DP = budget.1 ∧ rP = budget.2 ∧ P₀.A = A' ∧ P₀.r = max r rP ∧
      P₀.mean = 0 ∧ P₀.oscillation 2 = P ∧
      (Function.Odd f →
        (∀ (t : I) x, v (t,-x) = -v (t,x) ∧ c (t,-x) = c (t,x) ∧
          b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x)) →
        ∀ i ∈ Finset.Icc 1 2, ∀ z ∈ Ω,
          P₀.mean i (soundSpaceReflect z.1)+P₀.oscillation i (soundProfileInputReflect z) =
            soundStateReflect (P₀.mean i z.1+P₀.oscillation i z)) := by
  obtain ⟨Cs,hCs,build⟩ := exists_actualFirstSoundProfilePrefix_with_cost
  refine ⟨Cs,hCs,?_⟩
  intro T w R A r θ H d C B N hT hA hr hθ hθ₁ hH hd hC hB K hK X Y v b c m₀ hm₀ hFlow FlowCost hFlowCost
    a f hf hPer hf₀ Cz K₂ K₀ amp φ hN A' I S Ω p Z κ R' P hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
    hCosts hZWords hκWords K₁ hφ hGrad hNz hTrans hAmpRate hForward budget
  obtain ⟨DP,rP,P₀,hDPcost,hrPcost,hAeq,hReq,hM,hSecond,_,_,hParity⟩ :=
    build hT hA hr hθ hθ₁ hH hd hC hB hK c hm₀ hFlow FlowCost hFlowCost a f hf hPer hf₀
      Cz K₂ K₀ amp φ hN hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed hCosts hZWords
      hκWords hφ hGrad hNz hTrans hAmpRate hForward
  exact ⟨DP,rP,P₀,hDPcost,hrPcost,hAeq,hReq,hM,hSecond,hParity⟩

end ChaplyginBlowup.Acoustic
