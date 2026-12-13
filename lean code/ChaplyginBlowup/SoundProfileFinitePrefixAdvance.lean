import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix

/-! Insert the results of an actual finite recursion step. Earlier levels
keep both their functions and their individual closed time grades. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxHeartbeats 15000000 in
theorem ClosedSoundProfilePrefix.advance {T a R : ℝ} {N n : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    {leading : SoundProfile} (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (hn : 2 ≤ n) (hnN : n < N) (Mn : SpaceTime → SoundState) (Un Pnext : SoundProfile)
    {DM AM DK AK rK DP AP rP : ℝ} (hDM : 0 ≤ DM) (hDK : 0 ≤ DK) (hDP : 0 ≤ DP)
    (hrP : 1 ≤ rP) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Ω₀ := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let q := finiteProfileTimeGrade N n
    let M := Function.update (Function.update P.mean n Mn) (n+1) 0
    let U := Function.update (Function.update P.oscillation n Un) (n+1) Pnext
    let Hm := Function.update (Function.update P.meanCap n (fun _ => DM)) (n+1) 0
    let Hu := Function.update (Function.update P.oscillationCap n (fun j => P.oscillationCap n j+DK)) (n+1) (fun _ => DP)
    let A := max P.A (max AM (max AK AP))
    let r := max P.r (max rK rP)
    let Ang (F : SoundProfile) := ∀ z ∈ S, Function.Periodic (fun β => F (z,β)) (2*Real.pi) ∧
      averageOf (2*Real.pi) (fun β => F (z,β)) = 0
    let Supp (F : SoundProfile) := ∀ (t : I) y, y ∉ K → ∀ β, F ((t,X (t,y)),β) = 0
    ContDiffOn ℝ ∞ Mn S → (∀ x : Space, (Mn (0,x)).snd = 0) →
    ClosedProfileCylinderBounds T a R AM P.r q (fun _ => 1) (Mn ∘ Prod.fst) (fun _ => DM) →
    ContDiffOn ℝ ∞ Un Ω → Ang Un → Supp Un →
    ClosedProfileCylinderBounds T a R (max P.A AK) (max P.r rK) q amp Un (fun j => P.oscillationCap n j+DK) →
    ContDiffOn ℝ ∞ Pnext Ω → Ang Pnext → Supp Pnext →
    ClosedProfileCylinderBounds T a R AP rP q amp Pnext (fun _ => DP) →
    (∃ ell σ : SpaceTime × ℝ → ℝ, ContDiffOn ℝ ∞ ell Ω ∧ ContDiffOn ℝ ∞ σ Ω ∧
      Pnext = (fun z => (ell z • normal z.1,σ z))) →
    (∀ j ≤ n, EqOn (soundProfileCoefficient N j old φ (fun i z => M i z.1+U i z)) 0 Ω₀) →
    ∃ P' : ClosedSoundProfilePrefix T a R N (n+1) X normal K old φ amp leading,
      P'.mean = M ∧ P'.oscillation = U ∧ P'.meanCap = Hm ∧ P'.oscillationCap = Hu ∧ P'.A = A ∧ P'.r = r := by
  intro I S Ω Ω₀ q M U Hm Hu A r Ang Supp hMn hMn₀ hMnB hUn hUnAng hUnSupp hUnB
    hPnext hPnextAng hPnextSupp hPnextB hPolar hCancel
  have hA₀ : P.A ≤ A := le_max_left _ _
  have hr₀ : P.r ≤ r := le_max_left _ _
  have hr₁ := zero_le_one.trans P.radius_one_le
  have hAM : AM ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAK : AK ≤ A := ((le_max_left AK AP).trans (le_max_right AM _)).trans (le_max_right _ _)
  have hAP : AP ≤ A := ((le_max_right AK AP).trans (le_max_right AM _)).trans (le_max_right _ _)
  have hrK' : rK ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrP' : rP ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hn' : n ≠ n+1 := Nat.ne_of_lt (Nat.lt_succ_self n)
  have hMcurr : M n = Mn := by simp only [M,Function.update_of_ne hn',Function.update_self]
  have hMnext : M (n+1) = 0 := Function.update_self _ _ _
  have hMprev (i : ℕ) (hi : i ≠ n) (hi' : i ≠ n+1) : M i = P.mean i := by
    simp only [M,Function.update_of_ne hi',Function.update_of_ne hi]
  have hHmcurr : Hm n = fun _ => DM := by simp only [Hm,Function.update_of_ne hn',Function.update_self]
  have hHmnext : Hm (n+1) = 0 := Function.update_self _ _ _
  have hHmprev (i : ℕ) (hi : i ≠ n) (hi' : i ≠ n+1) : Hm i = P.meanCap i := by
    simp only [Hm,Function.update_of_ne hi',Function.update_of_ne hi]
  have hUcurr : U n = Un := by simp only [U,Function.update_of_ne hn',Function.update_self]
  have hUnext : U (n+1) = Pnext := Function.update_self _ _ _
  have hUprev (i : ℕ) (hi : i ≠ n) (hi' : i ≠ n+1) : U i = P.oscillation i := by
    simp only [U,Function.update_of_ne hi',Function.update_of_ne hi]
  have hHucurr : Hu n = fun j => P.oscillationCap n j+DK := by
    simp only [Hu,Function.update_of_ne hn',Function.update_self]
  have hHunext : Hu (n+1) = fun _ => DP := Function.update_self _ _ _
  have hHuprev (i : ℕ) (hi : i ≠ n) (hi' : i ≠ n+1) : Hu i = P.oscillationCap i := by
    simp only [Hu,Function.update_of_ne hi',Function.update_of_ne hi]
  have hCapCurr (j : ℕ) : 0 ≤ P.oscillationCap n j+DK := add_nonneg (P.caps_nonneg n j).2 hDK
  have hCaps (i j : ℕ) : 0 ≤ Hm i j ∧ 0 ≤ Hu i j := by
    by_cases hi' : i=n+1
    · subst i
      rw [hHmnext,hHunext]
      exact ⟨le_rfl,hDP⟩
    · by_cases hi : i=n
      · subst i
        rw [hHmcurr,hHucurr]
        exact ⟨hDM,hCapCurr j⟩
      · rw [hHmprev i hi hi',hHuprev i hi hi']
        exact P.caps_nonneg i j
  have hMean (i : ℕ) (hi : i ∈ Finset.Icc 1 (n+1-1)) :
      ContDiffOn ℝ ∞ (M i) S ∧
      ClosedProfileCylinderBounds T a R A r (finiteProfileTimeGrade N i) (fun _ => 1) (M i ∘ Prod.fst) (Hm i) ∧
      (∀ x : Space, (M i (0,x)).snd = 0) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    by_cases he : i=n
    · subst i
      rw [hMcurr,hHmcurr]
      exact ⟨hMn,hMnB.mono hAM hr₁ hr₀ le_rfl (fun _ _ => hDM),hMn₀⟩
    · have hne : i ≠ n+1 := by omega
      have hprev : i ∈ Finset.Icc 1 (n-1) := Finset.mem_Icc.mpr ⟨hlo,by omega⟩
      rw [hMprev i he hne,hHmprev i he hne]
      exact ⟨P.mean_smooth i hprev,(P.mean_bounds i hprev).mono hA₀ hr₁ hr₀ le_rfl
        (fun j _ => (P.caps_nonneg i j).1),P.mean_initial_sound i hprev⟩
  have hOsc (i : ℕ) (hi : i ∈ Finset.Icc 1 (n+1)) :
      ContDiffOn ℝ ∞ (U i) Ω ∧ Ang (U i) ∧ Supp (U i) ∧
      ClosedProfileCylinderBounds T a R A r (finiteProfileTimeGrade N i+(if i=n+1 then 1 else 0)) amp (U i) (Hu i) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    by_cases he : i=n+1
    · subst i
      rw [hUnext,hHunext]
      have hgrade : finiteProfileTimeGrade N (n+1)+(if n+1=n+1 then 1 else 0) ≤ q := by
        simp only [if_true]
        exact (finiteProfileTimeGrade_step hnN).le
      exact ⟨hPnext,hPnextAng,hPnextSupp,hPnextB.mono hAP (zero_le_one.trans hrP) hrP' hgrade (fun _ _ => hDP)⟩
    · rw [if_neg he,Nat.add_zero]
      by_cases hc : i=n
      · subst i
        rw [hUcurr,hHucurr]
        exact ⟨hUn,hUnAng,hUnSupp,hUnB.mono (max_le hA₀ hAK) (hr₁.trans (le_max_left _ _))
          (max_le hr₀ hrK') le_rfl (fun j _ => hCapCurr j)⟩
      · have hprev : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hlo,by omega⟩
        rw [hUprev i hc he,hHuprev i hc he]
        exact ⟨P.oscillation_smooth i hprev,P.oscillation_periodic i hprev,P.oscillation_support i hprev,
          (P.oscillation_bounds i hprev).mono hA₀ hr₁ hr₀ (Nat.le_add_right _ _) (fun j _ => (P.caps_nonneg i j).2)⟩
  have hMfirst : M 1 = 0 := (hMprev 1 (by omega) (by omega)).trans P.mean_first_zero
  have hUfirst : U 1 = leading := (hUprev 1 (by omega) (by omega)).trans P.first_eq
  let P' : ClosedSoundProfilePrefix T a R N (n+1) X normal K old φ amp leading :=
    ⟨M,U,A,r,Hm,Hu,P.exponent_nonneg.trans hA₀,P.radius_one_le.trans hr₀,hCaps,
      fun i hi => (hMean i hi).1,fun i hi => (hMean i hi).2.1,fun i hi => (hMean i hi).2.2,hMfirst,hMnext,
      fun i hi => (hOsc i hi).1,fun i hi => (hOsc i hi).2.1,fun i hi => (hOsc i hi).2.2.1,fun i hi => (hOsc i hi).2.2.2,
      hUfirst,by rw [hUnext]; exact hPolar,fun j hj => hCancel j (by omega)⟩
  exact ⟨P',rfl,rfl,rfl,rfl,rfl,rfl⟩

end ChaplyginBlowup.Acoustic
