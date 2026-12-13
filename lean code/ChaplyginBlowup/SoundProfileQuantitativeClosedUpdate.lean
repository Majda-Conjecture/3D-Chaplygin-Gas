import ChaplyginBlowup.SoundProfileActualSplitStageUpdate
import ChaplyginBlowup.SoundProfileLongitudinalFromActualInput

/-! The same remainder that cancels the current Laurent coefficient
also yields the next longitudinal estimate in the physical cylinder. -/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxHeartbeats 18000000 in
theorem exists_quantitative_closedProfileUpdate_with_cost_after_transverse :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w Rw A r θ H d C Bphase H₂ H₀ : ℝ} {n N q : ℕ} (hT : 0 < T) (hn : 2 ≤ n) (hN : n < N)
      (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ Bphase) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀)
      {K : Set Space} (hK : IsCompact K) (v b X Y : SpaceTime → Space) (c φ : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (J : ℕ → ℝ) (hJ : J 0 ≤ H)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (R : SoundProfile) (κ : SpaceTime × ℝ → Space)
      (a : SpaceTime → Space) (f fθ : SpaceTime × ℝ → ℝ) (amp : Icc (0:ℝ) T → ℝ),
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
    let Araw := closedProfileAcousticInput T p n Z b M U κ
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) q 0 A' r J →
    ProfileTotalJetBound T c q 0 A' r (fun _ => C) → ProfileTotalJetBound T b q 0 A' r (fun _ => Bphase) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    ContDiffOn ℝ ∞ Araw Ω →
    (∀ (t : I) k, k ≤ q → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre Araw) k t m
      MemLp J 2 (profileCylinderMeasure w Rw) ∧ lpNorm J 2 (profileCylinderMeasure w Rw) ≤ H₂*weight (m+k+1) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm J ∞ (profileCylinderMeasure 0 Rw) ≤ H₀*weight (m+k+1) A r) →
    let budget := closedLongitudinalStepArrayBudget Cs A r θ H d C Bphase H₂ H₀ m₀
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
  obtain ⟨Cs,hCs,hLong⟩ := exists_actualLongitudinalProfile_arrays_with_cost_of_closed_step
  refine ⟨Cs,hCs,?_⟩
  intro T w Rw A r θ H d C B H₂ H₀ n N q hT hn hN hA hr hθ hθ₁ hH hd hC hB h₂ h₀ K hK v b X Y c φ
    m₀ hm₀ hFlow J hJ M U R κ a f fθ amp p A' I S O Ω Ω₀ Z V V₀ W Kfield F F₀ G read
    hv hc hb hφ hX hY hR hκ hInv hNz hFamily hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate
    hGrad hTransport hOrth hFirst hFirstθ hCancel Araw hamp hDX hCJ hBJ hPhase hSpeed hAraw hRawWords budget
  have hp : 0 < p := by dsimp only [p]; positivity
  obtain ⟨R',hR',hR'Eq,hR'Per,hR'Off,hRead,hP,hPAng,hPOff,hCancel'⟩ :=
    exists_actual_closedProfileUpdate_after_transverse hT hp hn hN hK.isClosed v b X Y c φ M U R κ a f fθ
      hv hc hb hφ hX hY hR hκ hInv hNz hFamily hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate
      hGrad hTransport hOrth hFirst hFirstθ hCancel
  have hEarlier (i : ℕ) (hi : i ∈ Finset.Icc 1 (n-1)) :
      ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    have h := hFamily i (Finset.mem_Icc.mpr ⟨hl,hr.trans (Nat.sub_le _ _)⟩)
    exact ⟨h.1,h.2.1⟩
  have hBack (t : I) (x : Space) : X (t,Y (t,x)) = x := (hInv t t.property x).2
  have hOff {E : Type} [Zero E] (P : SpaceTime × ℝ → E)
      (h : ∀ t ∈ I, ∀ y ∉ K, ∀ β, P ((t,X (t,y)),β) = 0) :
      ∀ z ∈ Ω, Y z.1 ∉ K → P z = 0 := by
    rintro ⟨⟨s,x⟩,β⟩ hz hOut
    let t : I := ⟨s,hz.1.1⟩
    have hh := h t t.property (Y (t,x)) hOut β
    rwa [hBack t x] at hh
  obtain ⟨D,rP,hDCost,hrCost,hD,hrP,_,hPOff',_,hWords⟩ :=
    hLong (a := w) (R := Rw) (N := q) hT (by omega : 1 ≤ n) hA hr hθ hθ₁ hH hd hC hB h₂ h₀
      hK c hm₀ hFlow J hJ M U κ R' amp hamp hDX hCJ hBJ hY hv hc hb hκ hAraw hBack hPhase hSpeed
      hEarlier (fun i hi => (hFamily i hi).2.2) (fun z hz => (hκAng z hz).1)
      (fun i hi => hOff (U i) (hUoff i hi))
      (hOff κ hκoff) (hOff R' hR'Off) hR'Per (fun t => hRead t t.property) hRawWords
  exact ⟨R',D,rP,hDCost,hrCost,hD,hrP,hR',hR'Eq,hP,hPOff',hPAng,hCancel',hWords⟩

set_option maxHeartbeats 18000000 in
theorem exists_quantitative_closedProfileUpdate_after_transverse :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w Rw A r θ H d C Bphase H₂ H₀ : ℝ} {n N q : ℕ} (hT : 0 < T) (hn : 2 ≤ n) (hN : n < N)
      (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ Bphase) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀)
      {K : Set Space} (hK : IsCompact K) (v b X Y : SpaceTime → Space) (c φ : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (J : ℕ → ℝ) (hJ : J 0 ≤ H)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (R : SoundProfile) (κ : SpaceTime × ℝ → Space)
      (a : SpaceTime → Space) (f fθ : SpaceTime × ℝ → ℝ) (amp : Icc (0:ℝ) T → ℝ),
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
    let Araw := closedProfileAcousticInput T p n Z b M U κ
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) q 0 A' r J →
    ProfileTotalJetBound T c q 0 A' r (fun _ => C) → ProfileTotalJetBound T b q 0 A' r (fun _ => Bphase) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    ContDiffOn ℝ ∞ Araw Ω →
    (∀ (t : I) k, k ≤ q → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre Araw) k t m
      MemLp J 2 (profileCylinderMeasure w Rw) ∧ lpNorm J 2 (profileCylinderMeasure w Rw) ≤ H₂*weight (m+k+1) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 Rw) ∧ lpNorm J ∞ (profileCylinderMeasure 0 Rw) ≤ H₀*weight (m+k+1) A r) →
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
  obtain ⟨Cs,hCs,hStep⟩ := exists_quantitative_closedProfileUpdate_with_cost_after_transverse
  refine ⟨Cs,hCs,?_⟩
  intro T w Rw A r θ H d C B H₂ H₀ n N q hT hn hN hA hr hθ hθ₁ hH hd hC hB h₂ h₀ K hK v b X Y c φ
    m₀ hm₀ hFlow J hJ M U R κ a f fθ amp p A' I S O Ω Ω₀ Z V V₀ W Kfield F F₀ G read
    hv hc hb hφ hX hY hR hκ hInv hNz hFamily hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate
    hGrad hTransport hOrth hFirst hFirstθ hCancel Araw hamp hDX hCJ hBJ hPhase hSpeed hAraw hRawWords
  obtain ⟨R',D,rP,_,_,hData⟩ := hStep hT hn hN hA hr hθ hθ₁ hH hd hC hB h₂ h₀ hK
    v b X Y c φ hm₀ hFlow J hJ M U R κ a f fθ amp hv hc hb hφ hX hY hR hκ hInv hNz hFamily
    hUoff hMeanU hMeanEq hRem hκAng hκOrth hκoff hRate hGrad hTransport hOrth hFirst hFirstθ hCancel
    hamp hDX hCJ hBJ hPhase hSpeed hAraw hRawWords
  exact ⟨R',D,rP,hData⟩

end ChaplyginBlowup.Acoustic
