import ChaplyginBlowup.SoundProfileActualFiniteStep
import ChaplyginBlowup.SoundProfileFirstStageFromDrive

/-! Maintain the actual profiles up to the current incoming longitudinal
wave. Completed levels retain their own time grades. At the final level
only the incoming acoustic profile is used. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

/-- The paper's time grade of each completed mean and transverse profile. -/
def finiteProfileTimeGrade (N i : ℕ) : ℕ := N-i+2

/-- Two norms of the actual ordered jets on the physical period cylinder.
The amplitude is applied after taking the derivatives. -/
def ClosedProfileCylinderBounds (T a R A r : ℝ) (q : ℕ)
    (amp : Icc (0:ℝ) T → ℝ) (V : SoundProfile) (H : ℕ → ℝ) : Prop :=
  ∀ (t : Icc (0:ℝ) T) j, j ≤ q → ∀ m,
    let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre V) j t m
    let b := H j*weight (m+j) A r
    MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ b ∧
    MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ b

theorem ClosedProfileCylinderBounds.mono {T a R A r A' r' : ℝ} {q q' : ℕ}
    {amp : Icc (0:ℝ) T → ℝ} {V : SoundProfile} {H : ℕ → ℝ}
    (h : ClosedProfileCylinderBounds T a R A r q amp V H) (hA : A ≤ A') (hr : 0 ≤ r)
    (hR : r ≤ r') (hq : q' ≤ q) (hH : ∀ j ≤ q', 0 ≤ H j) :
    ClosedProfileCylinderBounds T a R A' r' q' amp V H := by
  intro t j hj m
  obtain ⟨h₂,hb₂,h₀,hb₀⟩ := h t j (hj.trans hq) m
  have hpay := mul_le_mul_of_nonneg_left (weight_le_of_parameters hA hr hR (m+j)) (hH j hj)
  exact ⟨h₂,hb₂.trans hpay,h₀,hb₀.trans hpay⟩

theorem ClosedProfileCylinderBounds.zero (T a R A r : ℝ) (q : ℕ)
    (amp : Icc (0:ℝ) T → ℝ) : ClosedProfileCylinderBounds T a R A r q amp 0 0 := by
  intro t j hj m
  have hF : profileSoundFibre (0 : SoundProfile) = (fun _ => 0) := by
    funext z
    exact soundFibreEquiv.map_zero
  have hS : profileSlabTimeSlice T (fun _ : ℝ × (Space × ℝ) => (0:AcousticFibre)) j t = fun _ => 0 := by
    funext x
    change iteratedDerivWithin j (fun _ : ℝ => (0:AcousticFibre)) (Icc 0 T) t = 0
    simp only [iteratedDerivWithin_const,ite_self]
  have hJ : profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
      (profileSoundFibre (0 : SoundProfile)) j t m = 0 := by
    change (fun z => (amp t)⁻¹ • orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (0 : SoundProfile)) j t) z m) = 0
    rw [hF,hS]
    funext x
    apply PiLp.ext
    intro d
    change (amp t)⁻¹ • orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ d))
      (fun _ : Space × ℝ => (0:AcousticFibre)) x = 0
    rw [orderedDerivative_zero,Pi.zero_apply,smul_zero]
  dsimp only [Pi.zero_apply,zero_mul]
  rw [hJ]
  exact ⟨MemLp.zero,by simp,MemLp.zero,by simp⟩

theorem finiteProfileTimeGrade_step {N i : ℕ} (hi : i < N) :
    finiteProfileTimeGrade N (i+1)+1 = finiteProfileTimeGrade N i := by
  unfold finiteProfileTimeGrade
  omega

theorem finiteProfileTimeGrade_terminal (N : ℕ) : finiteProfileTimeGrade N N+1 = 3 := by
  simp [finiteProfileTimeGrade]

/-- The input and output family of a finite recursion step. The `mean`
and `oscillation` are already completed below `n`. At `n`, `mean n = 0`,
and `oscillation n` is exactly the incoming longitudinal wave. -/
structure ClosedSoundProfilePrefix
    (T a R : ℝ) (N n : ℕ) (X normal : SpaceTime → Space) (K : Set Space)
    (old : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (amp : Icc (0:ℝ) T → ℝ)
    (leading : SoundProfile) where
  mean : ℕ → SpaceTime → SoundState
  oscillation : ℕ → SoundProfile
  A : ℝ
  r : ℝ
  meanCap : ℕ → ℕ → ℝ
  oscillationCap : ℕ → ℕ → ℝ
  exponent_nonneg : 0 ≤ A
  radius_one_le : 1 ≤ r
  caps_nonneg : ∀ i j, 0 ≤ meanCap i j ∧ 0 ≤ oscillationCap i j
  mean_smooth : ∀ i ∈ Finset.Icc 1 (n-1),
    ContDiffOn ℝ ∞ (mean i) (Icc (0:ℝ) T ×ˢ (univ : Set Space))
  mean_bounds : ∀ i ∈ Finset.Icc 1 (n-1), ClosedProfileCylinderBounds T a R A r
    (finiteProfileTimeGrade N i) (fun _ => 1) (mean i ∘ Prod.fst) (meanCap i)
  mean_initial_sound : ∀ i ∈ Finset.Icc 1 (n-1), ∀ x : Space, (mean i (0,x)).snd = 0
  mean_first_zero : mean 1 = 0
  mean_incoming_zero : mean n = 0
  oscillation_smooth : ∀ i ∈ Finset.Icc 1 n,
    ContDiffOn ℝ ∞ (oscillation i) ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))
  oscillation_periodic : ∀ i ∈ Finset.Icc 1 n, ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
    Function.Periodic (fun t => oscillation i (z,t)) (2*Real.pi) ∧ averageOf (2*Real.pi) (fun t => oscillation i (z,t)) = 0
  oscillation_support : ∀ i ∈ Finset.Icc 1 n, ∀ (t : Icc (0:ℝ) T) y, y ∉ K →
    ∀ β, oscillation i ((t,X (t,y)),β) = 0
  oscillation_bounds : ∀ i ∈ Finset.Icc 1 n, ClosedProfileCylinderBounds T a R A r
    (finiteProfileTimeGrade N i+(if i=n then 1 else 0)) amp (oscillation i) (oscillationCap i)
  first_eq : oscillation 1 = leading
  incoming_polarized : ∃ ell σ : SpaceTime × ℝ → ℝ,
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ ell Ω ∧ ContDiffOn ℝ ∞ σ Ω ∧ oscillation n = (fun z => (ell z • normal z.1,σ z))
  coefficients_zero : ∀ j < n,
    EqOn (soundProfileCoefficient N j old φ (fun i z => mean i z.1+oscillation i z)) 0
      ((Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))

theorem closedSoundProfilePrefix_of_firstProfiles_with_cost {T a R A r : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (X normal : SpaceTime → Space) (K : Set Space)
    (old : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (amp : Icc (0:ℝ) T → ℝ)
    (leading : SoundProfile) (V : ℕ → SoundProfile) (C₁ C₂ : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ω₀ := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    V 1 = leading →
    (∀ i ∈ Finset.Icc 1 2, ContDiffOn ℝ ∞ (V i) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun β => V i (z,β)) (2*Real.pi) ∧ averageOf (2*Real.pi) (fun β => V i (z,β)) = 0) ∧
      (∀ (t : I) y, y ∉ K → ∀ β, V i ((t,X (t,y)),β) = 0)) →
    (∃ ell σ : SpaceTime × ℝ → ℝ, ContDiffOn ℝ ∞ ell Ω ∧ ContDiffOn ℝ ∞ σ Ω ∧
      V 2 = (fun z => (ell z • normal z.1,σ z))) →
    (∀ j < 2, EqOn (soundProfileCoefficient N j old φ V) 0 Ω₀) →
    ClosedProfileCylinderBounds T a R A r (N+1) amp (V 1) C₁ →
    ClosedProfileCylinderBounds T a R A r (N+1) amp (V 2) C₂ →
    ∃ P : ClosedSoundProfilePrefix T a R N 2 X normal K old φ amp leading,
      P.mean = 0 ∧ P.oscillation = V ∧ P.A = A ∧ P.r = r ∧
        P.meanCap = 0 ∧ P.oscillationCap = (fun i j => if i=1 then max 0 (C₁ j) else max 0 (C₂ j)) := by
  intro I S Ω Ω₀ hFirst hProfiles hPolar hCancel hV₁ hV₂
  let cap (i j : ℕ) := if i=1 then max 0 (C₁ j) else max 0 (C₂ j)
  let hP : ClosedSoundProfilePrefix T a R N 2 X normal K old φ amp leading := by
    refine ⟨0,V,A,r,0,cap,hA,hr,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,hFirst,hPolar,?_⟩
    · intro i j
      refine ⟨le_rfl,?_⟩
      unfold cap
      split <;> exact le_max_left _ _
    · intro i hi
      exact contDiffOn_const
    · intro i hi
      exact ClosedProfileCylinderBounds.zero T a R A r (finiteProfileTimeGrade N i) (fun _ => 1)
    · intro i hi x
      rfl
    · intro i hi
      exact (hProfiles i hi).1
    · intro i hi
      exact (hProfiles i hi).2.1
    · intro i hi
      exact (hProfiles i hi).2.2
    · intro i hi t j hj m
      have hh : i=1 ∨ i=2 := by have := Finset.mem_Icc.mp hi; omega
      have hnonneg : 0 ≤ weight (m+j) A r := by unfold weight; positivity
      rcases hh with rfl|rfl
      · have hgrade : j ≤ N+1 := by
          simp only [finiteProfileTimeGrade,show (1:ℕ) ≠ 2 by decide,if_false,Nat.add_zero] at hj
          omega
        obtain ⟨h₂,hb₂,h₀,hb₀⟩ := hV₁ t j hgrade m
        have hpay := mul_le_mul_of_nonneg_right (le_max_right 0 (C₁ j)) hnonneg
        exact ⟨h₂,by simpa only [cap,if_true] using hb₂.trans hpay,h₀,by simpa only [cap,if_true] using hb₀.trans hpay⟩
      · have hgrade : j ≤ N+1 := by
          simp only [finiteProfileTimeGrade,if_true] at hj
          omega
        obtain ⟨h₂,hb₂,h₀,hb₀⟩ := hV₂ t j hgrade m
        have hpay := mul_le_mul_of_nonneg_right (le_max_right 0 (C₂ j)) hnonneg
        exact ⟨h₂,by simpa only [cap,if_neg (show (2:ℕ) ≠ 1 by decide)] using hb₂.trans hpay,h₀,
          by simpa only [cap,if_neg (show (2:ℕ) ≠ 1 by decide)] using hb₀.trans hpay⟩
    · intro j hj
      simpa only [Pi.zero_apply,zero_add] using hCancel j hj
  exact ⟨hP,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem closedSoundProfilePrefix_of_firstProfiles {T a R A r : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (X normal : SpaceTime → Space) (K : Set Space)
    (old : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (amp : Icc (0:ℝ) T → ℝ)
    (leading : SoundProfile) (V : ℕ → SoundProfile) (C₁ C₂ : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ω₀ := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    V 1 = leading →
    (∀ i ∈ Finset.Icc 1 2, ContDiffOn ℝ ∞ (V i) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun β => V i (z,β)) (2*Real.pi) ∧ averageOf (2*Real.pi) (fun β => V i (z,β)) = 0) ∧
      (∀ (t : I) y, y ∉ K → ∀ β, V i ((t,X (t,y)),β) = 0)) →
    (∃ ell σ : SpaceTime × ℝ → ℝ, ContDiffOn ℝ ∞ ell Ω ∧ ContDiffOn ℝ ∞ σ Ω ∧
      V 2 = (fun z => (ell z • normal z.1,σ z))) →
    (∀ j < 2, EqOn (soundProfileCoefficient N j old φ V) 0 Ω₀) →
    ClosedProfileCylinderBounds T a R A r (N+1) amp (V 1) C₁ →
    ClosedProfileCylinderBounds T a R A r (N+1) amp (V 2) C₂ →
    ∃ P : ClosedSoundProfilePrefix T a R N 2 X normal K old φ amp leading,
      P.mean = 0 ∧ P.oscillation = V ∧ P.A = A ∧ P.r = r := by
  intro I S Ω Ω₀ hFirst hProfiles hPolar hCancel hV₁ hV₂
  obtain ⟨P,hM,hV,hPA,hPr,_,_⟩ := closedSoundProfilePrefix_of_firstProfiles_with_cost
    hN hA hr X normal K old φ amp leading V C₁ C₂ hFirst hProfiles hPolar hCancel hV₁ hV₂
  exact ⟨P,hM,hV,hPA,hPr⟩

theorem ClosedSoundProfilePrefix.closedTimeSlots {T a R : ℝ} {N : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    {leading : SoundProfile} (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading) :
    (∀ i ∈ Finset.Icc 1 (N-1), ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1)
      (P.mean i ∘ Prod.fst) (P.meanCap i)) ∧
    (∀ i ∈ Finset.Icc 1 N, ClosedProfileCylinderBounds T a R P.A P.r 3 amp (P.oscillation i) (P.oscillationCap i)) := by
  have hr := zero_le_one.trans P.radius_one_le
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨hi₁,hiN⟩ := Finset.mem_Icc.mp hi
    exact (P.mean_bounds i hi).mono le_rfl hr le_rfl (by
      unfold finiteProfileTimeGrade
      omega) (fun j _ => (P.caps_nonneg i j).1)
  · intro i hi
    have hiN := (Finset.mem_Icc.mp hi).2
    apply (P.oscillation_bounds i hi).mono le_rfl hr le_rfl _ (fun j _ => (P.caps_nonneg i j).2)
    by_cases he : i=N
    · subst i
      simp [finiteProfileTimeGrade_terminal]
    · simp only [if_neg he,Nat.add_zero]
      unfold finiteProfileTimeGrade
      omega

set_option maxHeartbeats 10000000 in
theorem ClosedSoundProfilePrefix.completedStateWords {T a R Peak : ℝ} {N : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    {leading : SoundProfile} (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hT : 0 < T) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let cost (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    ∀ i ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V i) Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => V i (z,θ)) (2*Real.pi)) ∧
      ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) (V i) (cost i) ∧
      ∀ (t : I) j, j ≤ 3 → ∀ m x,
        ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T (profileSoundFibre (V i)) j t) x m‖ ≤
          cost i j*weight (m+j) P.A P.r := by
  intro I S Ω V cost i hi
  obtain ⟨hMeans,hOscs⟩ := P.closedTimeSlots
  have hMi : ContDiffOn ℝ ∞ (P.mean i) S ∧
      ClosedProfileCylinderBounds T a R P.A P.r 3 (fun _ => 1) (P.mean i ∘ Prod.fst) (P.meanCap i) := by
    by_cases he : i=N
    · subst i
      rw [P.mean_incoming_zero]
      refine ⟨contDiffOn_const,?_⟩
      have hF : ((0 : SpaceTime → SoundState) ∘ Prod.fst : SoundProfile) = 0 := rfl
      rw [hF]
      intro t j hj m
      obtain ⟨h₂,hb₂,h₀,hb₀⟩ := ClosedProfileCylinderBounds.zero T a R P.A P.r 3 (fun _ => 1) t j hj m
      simp only [Pi.zero_apply,zero_mul] at hb₂ hb₀
      have hnonneg : 0 ≤ P.meanCap N j*weight (m+j) P.A P.r :=
        mul_nonneg (P.caps_nonneg N j).1 (by unfold weight; have := P.radius_one_le; positivity)
      exact ⟨h₂,hb₂.trans hnonneg,h₀,hb₀.trans hnonneg⟩
    · obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
      have hprev : i ∈ Finset.Icc 1 (N-1) := Finset.mem_Icc.mpr ⟨hlo,by omega⟩
      exact ⟨P.mean_smooth i hprev,hMeans i hprev⟩
  have hFull (t : I) (j : ℕ) (hj : j ≤ 3) (m : ℕ) :=
    profile_completed_mixedNorms_le_of_split hT (hAmp t).1 (hAmp t).2 (zero_le_one.trans P.radius_one_le)
      (P.caps_nonneg i j).2 (P.caps_nonneg i j).2 (P.mean i) (P.oscillation i) t j m hMi.1
      (P.oscillation_smooth i hi) (fun z hz => (P.oscillation_periodic i hi z hz).1)
      (by simpa only [inv_one] using hMi.2 t j hj m) (hOscs i hi t j hj m)
  have hBase := hFull ⟨0,le_rfl,hT.le⟩ 0 (by decide) 0
  refine ⟨hBase.1,hBase.2.1,?_,?_⟩
  · intro t j hj m
    have h := hFull t j hj m
    simpa only [inv_one] using
      And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 h.2.2.2.2.2.1))
  · intro t j hj m x
    have h := (hFull t j hj m).2.2.2.2.2.2 x
    simpa only [profileSlabTimeWordJet,one_smul] using h

end ChaplyginBlowup.Acoustic
