import ChaplyginBlowup.SoundProfileQuantitativeTerminalArrays

/-! The fixed-order cost of the actual finite state and normalized
residual, with its coefficient chosen before the physical scale. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

/-- Terminal coefficient after the actual finite induction and the last
time shifts. The factorial term only uses the prescribed fixed order. -/
def finiteProfileTerminalCoefficient (Cshift Cmajor : ℝ) (N degree q : ℕ) : ℝ :=
  Cshift*(1020+3*((N:ℝ)+1))*finiteSoundProfileLevelMajorant Cmajor N degree (N-2)*
    (1+(q:ℝ)+(q:ℝ)^16)+2*Real.log (q.factorial:ℝ)

set_option maxHeartbeats 7000000 in
theorem finiteProfileTerminalCoefficient_bounds
    {Cshift Cmajor Ξ ΞA : ℝ} (hShift : 1 ≤ Cshift) (hMajor : 1 ≤ Cmajor)
    (hΞ : 1 ≤ Ξ) (hAΞ : ΞA ≤ Ξ) {N degree m q : ℕ} (hm : m ≤ q) :
    let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
    let V := Cshift*(1020+3*((N:ℝ)+1))*M
    let Vlog := V*Ξ
    Real.exp Vlog*weight m (2*(M*ΞA)) (Real.exp Vlog) ≤
      Real.exp (finiteProfileTerminalCoefficient Cshift Cmajor N degree q*Ξ) := by
  intro M V Vlog
  have hM : 1 ≤ M := one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2)
  have hmℝ : (m:ℝ) ≤ (q:ℝ) := by exact_mod_cast hm
  have hSlope : 2*M ≤ V := by
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hM)
    have hBase : (2:ℝ) ≤ 1020+3*((N:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
    exact hBase.trans (le_mul_of_one_le_left (zero_le_two.trans hBase) hShift)
  have hBudget : 2*(M*ΞA) ≤ Vlog := calc
    _ = (2*M)*ΞA := by ring
    _ ≤ (2*M)*Ξ := mul_le_mul_of_nonneg_left hAΞ (mul_nonneg zero_le_two (zero_le_one.trans hM))
    _ ≤ Vlog := mul_le_mul_of_nonneg_right hSlope (zero_le_one.trans hΞ)
  have hV₀ : 0 ≤ V := (mul_nonneg zero_le_two (zero_le_one.trans hM)).trans hSlope
  have hLength : 1+(m:ℝ)+(m:ℝ)^16 ≤ 1+(q:ℝ)+(q:ℝ)^16 :=
    add_le_add (add_le_add le_rfl hmℝ) (pow_le_pow_left₀ (Nat.cast_nonneg m) hmℝ _)
  have hFact : Real.log (m.factorial:ℝ) ≤ Real.log (q.factorial:ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) (by exact_mod_cast Nat.factorial_le hm)
  have hLog : 0 ≤ 2*Real.log (q.factorial:ℝ) := mul_nonneg zero_le_two
    (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos q)))
  calc
    _ ≤ Real.exp (Vlog*(1+(m:ℝ)+(m:ℝ)^16)+2*Real.log (m.factorial:ℝ)) :=
      finiteProfileOutputWeight_fixedOrder hBudget m
    _ ≤ Real.exp (Vlog*(1+(q:ℝ)+(q:ℝ)^16)+2*Real.log (q.factorial:ℝ)) :=
      Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hLength
        (mul_nonneg hV₀ (zero_le_one.trans hΞ))) (mul_le_mul_of_nonneg_left hFact zero_le_two))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ Vlog*(1+(q:ℝ)+(q:ℝ)^16)+(2*Real.log (q.factorial:ℝ))*Ξ :=
          add_le_add le_rfl (le_mul_of_one_le_right hLog hΞ)
        _ = _ := by dsimp only [finiteProfileTerminalCoefficient,Vlog,V,M]; ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
/-- Read all fixed-order weighted traces from the same completed finite
field and residual. The output retains the exact residual identity. -/
theorem ClosedSoundProfilePrefix.stateAndResidualFixedWords_of_commonCost :
    ∃ Cshift : ℝ, 1 ≤ Cshift ∧
    ∀ {T a R Peak freq Ξ ΞA Cmajor : ℝ} {N degree q : ℕ}
      {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading),
      0 < T → 2 ≤ N → 1 ≤ freq → 0 ≤ Peak →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) → 1 ≤ ΞA → ΞA ≤ Ξ → 1 ≤ Cmajor →
      ∀ C B Hparent : ℕ → ℝ,
      let M := finiteSoundProfileLevelMajorant Cmajor N degree (N-2)
      let U := M*Ξ
      let UA := M*ΞA
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Si := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let d := transverseLabelAngleAxis
      let Z₀ (z : SpaceTime) := old z-((0,1):SoundState)
      let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
      let Z (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
      let F (z : SpaceTime × ℝ) := Z₀ z.1+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i z
      let Q := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
      let J (W : SoundProfile) (t : I) (j m : ℕ) := profileSlabTimeWordJet d 1 (profileSoundFibre W) j t m
      let bound := Real.exp (finiteProfileTerminalCoefficient Cshift Cmajor N degree q*Ξ)
      Peak ≤ Real.exp U → P.CommonCostBound U UA →
      ContDiffOn ℝ ∞ old S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ normal S →
      EqOn normal (spatialGradient φ) Si →
      EqOn (fun z => soundJetResidual (old z) (fderivWithin ℝ old S z)) 0 S →
      (∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ 0 ≤ B j ∧ B j ≤ Real.exp U) →
      (∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x, ‖J (old ∘ Prod.fst) t j m x‖ ≤ C j*weight (m+j) P.A P.r) →
      (∀ (t : I) j, j ≤ 2 → ∀ m x,
        ‖orderedWordJet d (profileSlabTimeSlice T (profilePhaseDirection normal) j t) x m‖ ≤ B j*weight (m+j) P.A P.r) →
      ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) (Z₀ ∘ Prod.fst) Hparent →
      ContDiffOn ℝ ∞ Z S ∧ ContDiffOn ℝ ∞ Q Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => Q (z,θ)) (2*Real.pi)) ∧
      EqOn (fun z => freq^N • soundJetResidual (Z z) (fderivWithin ℝ Z S z)) (Q ∘ phaseGraph freq φ) S ∧
      (∀ (t : I) j, j ≤ 3 → ∀ m ≤ q, let jf := J F t j m
        MemLp jf 2 (profileCylinderMeasure a R) ∧ lpNorm jf 2 (profileCylinderMeasure a R) ≤ bound ∧
        MemLp jf ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jf ∞ (profileCylinderMeasure 0 R) ≤ bound) ∧
      (∀ (t : I) j, j ≤ 2 → ∀ m ≤ q, let jq := J Q t j m
        MemLp jq 2 (profileCylinderMeasure a R) ∧ lpNorm jq 2 (profileCylinderMeasure a R) ≤ bound ∧
        MemLp jq ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jq ∞ (profileCylinderMeasure 0 R) ≤ bound) := by
  obtain ⟨Cshift,hShift,measure⟩ := ClosedSoundProfilePrefix.stateAndResidualClosedWords_of_commonCost
  refine ⟨Cshift,hShift,?_⟩
  intro T a R Peak freq Ξ ΞA Cmajor N degree q X normal K old φ amp leading P
    hT hN hf hPeak hAmp hA hΞ hMajor C B Hparent M U UA I S Si Ω d Z₀ V Z F Q J bound
    hPeakU hCost hOld hφ hNormal hGrad hExact hCB hPar hOldJet hNormalJet hParJet
  have hM : 1 ≤ M := one_le_finiteSoundProfileLevelMajorant hMajor N degree (N-2)
  obtain ⟨hZ,hQ,hPer,hRes,hF,hR⟩ := measure (U := U) (UA := UA) P hT hN hf hPeak hAmp
    (one_le_mul_of_one_le_of_one_le hM hA) (mul_le_mul_of_nonneg_left hΞ (zero_le_one.trans hM))
    hPeakU hCost C B Hparent hOld hφ hNormal hGrad hExact hCB hPar hOldJet hNormalJet hParJet
  have cost (m : ℕ) (hm : m ≤ q) :=
    finiteProfileTerminalCoefficient_bounds (N := N) (degree := degree) (ΞA := ΞA)
      hShift hMajor (hA.trans hΞ) hΞ hm
  have hAssoc : Cshift*(1020+3*((N:ℝ)+1))*U = (Cshift*(1020+3*((N:ℝ)+1))*M)*Ξ := by
    dsimp only [U]
    ring
  refine ⟨hZ,hQ,hPer,hRes,?_,?_⟩
  · intro t j hj m hm
    obtain ⟨h₂,hb₂,h₀,hb₀⟩ := hF t j hj m
    have paid := cost m hm
    rw [hAssoc] at hb₂ hb₀
    exact ⟨h₂,hb₂.trans paid,h₀,hb₀.trans paid⟩
  · intro t j hj m hm
    obtain ⟨h₂,hb₂,h₀,hb₀⟩ := hR t j hj m
    have paid := cost m hm
    rw [hAssoc] at hb₂ hb₀
    exact ⟨h₂,hb₂.trans paid,h₀,hb₀.trans paid⟩

end ChaplyginBlowup.Acoustic
