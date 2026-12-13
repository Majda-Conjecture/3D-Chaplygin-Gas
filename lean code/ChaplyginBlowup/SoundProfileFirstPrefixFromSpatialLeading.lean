import ChaplyginBlowup.LeadingProfileActualCylinderWords
import ChaplyginBlowup.SoundProfileActualFirstPrefix

/-! From the actual first wave's spatial arrays, start the prescribed
finite recursion with its own longitudinal primitive at grade `N+1`. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxRecDepth 14000 in
set_option maxHeartbeats 53000000 in
/-- Prepare the initial prefix of the finite profile recursion using the
same leading wave, exact parent, flow, phase and normalization. -/
theorem exists_actualFirstSoundProfilePrefix_of_spatialLeading_with_cost :
  ∃ Cg Ct Cs : ℝ, 0 < Cg ∧ 0 < Ct ∧ 0 < Cs ∧
  ∀ {T ℓ w R A r ρ H L θ Dpos dY Δinv Jinv Δ Jdet H₂ H₀ d C B : ℝ}
    (_hT : 0 < T) (_hw : 0 ≤ w) (_hR : 0 < R) (_hA : 0 ≤ A) (_hr : 1 ≤ r) (_hρ : 1 ≤ ρ)
    (_hH : 0 ≤ H) (_hL : 0 ≤ L) (_hθ : 0 < θ) (_hθ₁ : θ ≤ 1) (_hDpos : 0 ≤ Dpos) (_hdY : 0 ≤ dY)
    (_hH₂ : 0 ≤ H₂) (_hH₀ : 0 ≤ H₀) (_hd : 0 < d) (_hC : 0 ≤ C) (_hB : 0 ≤ B)
    {O K : Set Space} (_hO : IsOpen O) (_hK : IsClosed K) (_hKO : K ⊆ O) (_hBall : K ⊆ Metric.closedBall 0 (ℓ/2))
    (_hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (X Y v b a : SpaceTime → Space) (c φ : SpaceTime → ℝ) (f : ℝ → ℝ) (Cz : ℕ → ℝ)
    {N : ℕ} (_hN : 2 ≤ N) {m₀ : Space} (hm₀ : m₀ ≠ 0) (amp : Icc (0:ℝ) T → ℝ),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let K₁ (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let R' (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1) (closedProfileAcousticTransverseInput T Z κ z)
    let P₂ (z : SpaceTime × ℝ) := longitudinalProfile (2*Real.pi) (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    let J (t : I) (m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
      (fun z => κ ((z.1,z.2.1),z.2.2)) 0 t m
    let G (k : ℕ) := H*profileTimeFactor L k
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ φ S →
    ContDiff ℝ ∞ f → Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 → (∀ t, 0 < amp t) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ t : I, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, c z ≠ 0 ∧ b z ≠ 0) →
    EqOn b (spatialGradient φ) Si →
    (∀ z ∈ Si, materialDerivative v φ z = 0 ∧ ⟪b z,a z⟫_ℝ = 0) →
    (∀ z ∈ Si, materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, y ∉ K → a (t,X (t,y)) = 0) →
    (∀ (t : I) (y : Space), y ∈ K → d ≤ |c (t,X (t,y))|) →
    ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r G →
    ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r G →
    ProfileTotalJetBound T (v ∘ flowLift X) (N+1) 0 A r G →
    ProfileTotalJetBound T c (N+1) 0 A r (fun _ => C) → ProfileTotalJetBound T b (N+1) 0 A r (fun _ => B) →
    (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) → (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
    (∀ (t : I) m, 0 < m → ∀ y, ‖iteratedFDeriv ℝ m (fun x => X (t,x)) y‖ ≤ Dpos*weight m A ρ) →
    (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
    (∀ (t : I) m, 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (fun y => Y (t,y)) x‖ ≤ dY*weight m A r) →
    (∀ j ≤ N+1, 0 ≤ Cz j) →
    (∀ (t : I) j, j ≤ N+1 → ∀ m x, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x m‖ ≤ Cz j*weight (m+j) A r) →
    (∀ (t : I) m, MemLp (J t m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J t m) 2 (profileCylinderMeasure w R) ≤ H₂*weight m A r ∧
      MemLp (J t m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t m) ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight m A r) →
    let lead := closedLeadingProfileCylinderWordCosts Cg Ct A r ρ H L θ
      ‖(fixedTransverseFrame m₀ hm₀).toContinuousLinearMap‖ w R Dpos dY Δinv Jinv Δ Jdet H₂ H₀ (N+1)
    let D₁ := lead.1
    let A₁ := lead.2.1
    let r₁ := lead.2.2
    let A₂ := A₁+θ*(1+A₁)
    let forceCost := closedFirstAcousticDriveWordCap (N+1) Cz (fun _ => D₁)
    let ac := closedLongitudinalStepArrayBudget Cs A₁ r₁ θ H d C B forceCost forceCost m₀
    ∃ P : ClosedSoundProfilePrefix T w R N 2 X b K Z φ amp K₁,
      A ≤ P.A ∧ r ≤ P.r ∧ P.mean = 0 ∧ P.oscillation 2 = P₂ ∧
      P.A = A₂ ∧ P.r = max r₁ ac.2 ∧ P.meanCap = 0 ∧
      P.oscillationCap = (fun i _ => if i=1 then D₁ else max 0 ac.1) ∧
      (Function.Odd f →
        (∀ (t : I) x, v (t,-x) = -v (t,x) ∧ c (t,-x) = c (t,x) ∧
          b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x)) →
        ∀ i ∈ Finset.Icc 1 2, ∀ z ∈ Ω,
          P.mean i (soundSpaceReflect z.1)+P.oscillation i (soundProfileInputReflect z) =
            soundStateReflect (P.mean i z.1+P.oscillation i z)) := by
  obtain ⟨Cg,Ct,hCg,hCt,leadingWords⟩ := exists_actualLeadingProfileCylinderWords_with_cost
  obtain ⟨Cs,hCs,build⟩ := exists_actualFirstSoundProfilePrefix_with_cost
  refine ⟨Cg,Ct,Cs,hCg,hCt,hCs,?_⟩
  intro T ℓ w R A r ρ H L θ Dpos dY Δinv Jinv Δ Jdet H₂ H₀ d C B hT hw hR hA hr hρ hH hL hθ hθ₁ hDpos hdY hH₂ hH₀ hd hC hB
    O K hO hK hKO hBall hRegion X Y v b a c φ f Cz N hN m₀ hm₀ amp
    I S Si Ω Z κ K₁ R' P₂ J G hFlow hX hY hv hb ha hc hφ hf hPer hMean hamp hYX hXY hPhase hNonzero
    hGrad hTransport hRate hSupp hSound hDX hDY hV hCj hBj hYDisp hYDet hXPos hXDisp hXDet hYPos hCz hZ hFirst lead D₁ A₁ r₁ A₂ forceCost ac
  obtain ⟨hD₁,hAA₁,hrr₁,hLeading⟩ := leadingWords
    hT hw hR hA hr hρ hH hL hθ hθ₁ hDpos hdY hH₂ hH₀ hO hK hKO hBall hRegion X Y v b a f (N+1) hm₀ amp
    hFlow hX hY hv hb ha hf hYX hXY hPhase (fun z hz => (hNonzero z hz).2)
    (fun z hz => (hTransport z hz).2) hRate hSupp hDX hDY hV hYDisp hYDet hXPos hXDisp hXDet hYPos hFirst
  have hA₁ := hA.trans hAA₁
  have hr₁ := hr.trans hrr₁
  have hr₀ := zero_le_one.trans hr
  have hShift : A₁ ≤ A₁+θ*(1+A₁) := le_add_of_nonneg_right (by positivity)
  have hGG (j : ℕ) : 0 ≤ G j := mul_nonneg hH (profileTimeFactor_nonneg hL j)
  have hG₀ : G 0 ≤ H := by simp [G,profileTimeFactor]
  obtain ⟨DP,rP,P,hDP,hRP,hPA,hPr,hPM,hPP,hMC,hOC,hSym⟩ := build hT hA₁ hr₁ hθ hθ₁ hH hd hC hB
    (isCompact_closedBall (0:Space) (ℓ/2) |>.of_isClosed_subset hK hBall)
    c hm₀ hFlow G hG₀ a f hf hPer hMean Cz (fun _ => D₁) (fun _ => D₁) amp φ hN hamp
    (hDX.mono_weight (hAA₁.trans hShift) hr₀ hrr₁ le_rfl (fun j _ => hGG j))
    (hCj.mono_weight (hAA₁.trans hShift) hr₀ hrr₁ le_rfl (fun _ _ => hC))
    (hBj.mono_weight (hAA₁.trans hShift) hr₀ hrr₁ le_rfl (fun _ _ => hB))
    hY.continuousOn hv hc hb ha hXY hSupp (fun t y hy => hPhase y (hKO hy) t) hSound
    (fun j hj => ⟨hCz j hj,hD₁,hD₁⟩)
    (fun t j hj m x => (hZ t j hj m x).trans (mul_le_mul_of_nonneg_left
      (weight_le_of_parameters hAA₁ hr₀ hrr₁ (m+j)) (hCz j hj)))
    hLeading hφ hGrad hNonzero hTransport hRate hYX
  have hPr' : P.r = max r₁ ac.2 := hPr.trans (congrArg (max r₁) hRP)
  refine ⟨P,?_,?_,hPM,hPP,hPA,hPr',hMC,?_,hSym⟩
  · rw [hPA]
    exact hAA₁.trans hShift
  · rw [hPr]
    exact hrr₁.trans (le_max_left _ _)
  · funext i j
    rw [hOC]
    by_cases hi : i=1
    · simp only [hi,if_true,max_self]
      exact max_eq_right hD₁
    · simp only [hi,if_false]
      exact congrArg (max 0) hDP


set_option maxRecDepth 11000 in
set_option maxHeartbeats 18000000 in
theorem exists_actualFirstSoundProfilePrefix_of_spatialLeading
    {T ℓ w R A r ρ H L θ Dpos dY Δinv Jinv Δ Jdet H₂ H₀ d C B : ℝ}
    (hT : 0 < T) (hw : 0 ≤ w) (hR : 0 < R) (hA : 0 ≤ A) (hr : 1 ≤ r) (hρ : 1 ≤ ρ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hDpos : 0 ≤ Dpos) (hdY : 0 ≤ dY)
    (hH₂ : 0 ≤ H₂) (hH₀ : 0 ≤ H₀) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {O K : Set Space} (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O) (hBall : K ⊆ Metric.closedBall 0 (ℓ/2))
    (hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (X Y v b a : SpaceTime → Space) (c φ : SpaceTime → ℝ) (f : ℝ → ℝ) (Cz : ℕ → ℝ)
    {N : ℕ} (hN : 2 ≤ N) {m₀ : Space} (hm₀ : m₀ ≠ 0) (amp : Icc (0:ℝ) T → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let K₁ (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let R' (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1) (closedProfileAcousticTransverseInput T Z κ z)
    let P₂ (z : SpaceTime × ℝ) := longitudinalProfile (2*Real.pi) (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    let J (t : I) (m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
      (fun z => κ ((z.1,z.2.1),z.2.2)) 0 t m
    let G (k : ℕ) := H*profileTimeFactor L k
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ φ S →
    ContDiff ℝ ∞ f → Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 → (∀ t, 0 < amp t) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ t : I, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, c z ≠ 0 ∧ b z ≠ 0) →
    EqOn b (spatialGradient φ) Si →
    (∀ z ∈ Si, materialDerivative v φ z = 0 ∧ ⟪b z,a z⟫_ℝ = 0) →
    (∀ z ∈ Si, materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, y ∉ K → a (t,X (t,y)) = 0) →
    (∀ (t : I) (y : Space), y ∈ K → d ≤ |c (t,X (t,y))|) →
    ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r G →
    ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r G →
    ProfileTotalJetBound T (v ∘ flowLift X) (N+1) 0 A r G →
    ProfileTotalJetBound T c (N+1) 0 A r (fun _ => C) → ProfileTotalJetBound T b (N+1) 0 A r (fun _ => B) →
    (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) → (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
    (∀ (t : I) m, 0 < m → ∀ y, ‖iteratedFDeriv ℝ m (fun x => X (t,x)) y‖ ≤ Dpos*weight m A ρ) →
    (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
    (∀ (t : I) m, 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (fun y => Y (t,y)) x‖ ≤ dY*weight m A r) →
    (∀ j ≤ N+1, 0 ≤ Cz j) →
    (∀ (t : I) j, j ≤ N+1 → ∀ m x, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x m‖ ≤ Cz j*weight (m+j) A r) →
    (∀ (t : I) m, MemLp (J t m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J t m) 2 (profileCylinderMeasure w R) ≤ H₂*weight m A r ∧
      MemLp (J t m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t m) ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight m A r) →
    ∃ P : ClosedSoundProfilePrefix T w R N 2 X b K Z φ amp K₁,
      A ≤ P.A ∧ r ≤ P.r ∧ P.mean = 0 ∧ P.oscillation 2 = P₂ ∧
      (Function.Odd f →
        (∀ (t : I) x, v (t,-x) = -v (t,x) ∧ c (t,-x) = c (t,x) ∧
          b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x)) →
        ∀ i ∈ Finset.Icc 1 2, ∀ z ∈ Ω,
          P.mean i (soundSpaceReflect z.1)+P.oscillation i (soundProfileInputReflect z) =
            soundStateReflect (P.mean i z.1+P.oscillation i z)) := by
  obtain ⟨Cg,Ct,Cs,_,_,_,make⟩ := exists_actualFirstSoundProfilePrefix_of_spatialLeading_with_cost
  intro I S Si Ω Z κ K₁ R' P₂ J G hFlow hX hY hv hb ha hc hφ hf hPer hMean hamp hYX hXY hPhase hNonzero
    hGrad hTransport hRate hSupp hSound hDX hDY hV hCj hBj hYDisp hYDet hXPos hXDisp hXDet hYPos hCz hZ hFirst
  obtain ⟨P,hPA,hPr,hPM,hP₂,_,_,_,_,hSym⟩ := make hT hw hR hA hr hρ hH hL hθ hθ₁ hDpos hdY hH₂ hH₀
    hd hC hB hO hK hKO hBall hRegion X Y v b a c φ f Cz hN hm₀ amp
    hFlow hX hY hv hb ha hc hφ hf hPer hMean hamp hYX hXY hPhase hNonzero hGrad hTransport hRate hSupp hSound
    hDX hDY hV hCj hBj hYDisp hYDet hXPos hXDisp hXDet hYPos hCz hZ hFirst
  exact ⟨P,hPA,hPr,hPM,hP₂,hSym⟩

end ChaplyginBlowup.Acoustic
