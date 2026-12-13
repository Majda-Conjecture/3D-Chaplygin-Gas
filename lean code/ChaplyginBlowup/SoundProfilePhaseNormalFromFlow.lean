import ChaplyginBlowup.SoundProfileAcousticSymbolFromFlow

/-! The uniform bound for the squared phase normal is paid by the same
forward flow as the acoustic symbol, without a new sound-speed condition. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem closedProfile_phaseNormal_sq_lower_of_flow {T a r H : ℝ}
    {N : ℕ} {K : Set Space} {X Y v b : SpaceTime → Space}
    {m₀ : Space} (hm₀ : m₀ ≠ 0) (hH : 0 ≤ H)
    (hFlow : ClosedSlabFlowRegularity T X v) (C : ℕ → ℝ) (hC : C 0 ≤ H)
    (hDX : ProfileTotalJetBound T (velocityJacobian X) N 0 a r C)
    (hPhase : ∀ (t : Icc (0:ℝ) T) y, y ∈ K → b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y))
    (hInv : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x) :
    let δ := (‖m₀‖/(1+H))^2
    0 < δ ∧ ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), Y z ∈ K → δ ≤ ‖b z‖^2 := by
  intro δ
  have h := closedProfile_acousticSymbol_lower_of_flow (c := fun _ => 1) hm₀ hH zero_lt_one hFlow C hC hDX hPhase
    (fun _ _ _ => by simp)
  have hPos : 0 < δ := by simpa only [one_mul,δ] using h.1
  refine ⟨hPos,?_⟩
  rintro ⟨s,x⟩ hz hy
  let t : Icc (0:ℝ) T := ⟨s,hz.1⟩
  have hSize := h.2 t (Y (s,x)) hy
  rw [hInv t x] at hSize
  simpa only [one_mul,abs_one,δ] using hSize

end ChaplyginBlowup.Acoustic
