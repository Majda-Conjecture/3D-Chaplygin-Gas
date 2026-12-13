import ChaplyginBlowup.SoundProfileAdvanceEnvelope

/-! The two separate logarithmic scales in the finite-profile induction.
Index zero represents the completed leading level and the incoming P₂. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Acoustic

/-- The polynomial majorant used before the frequency is chosen. Index `k`
means that levels `1` through `k+1` have been completed. -/
def finiteSoundProfileLevelMajorant (C : ℝ) (N d : ℕ) : ℕ → ℝ :=
  Nat.rec (C*((N:ℝ)+2)^d) (fun k L => C*((N:ℝ)+(k:ℝ)+3)^d*(1+L)^d)

theorem one_le_finiteSoundProfileLevelMajorant {C : ℝ} (hC : 1 ≤ C) (N d k : ℕ) :
    1 ≤ finiteSoundProfileLevelMajorant C N d k := by
  induction k with
  | zero =>
    exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N]))
  | succ k hk =>
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) k])))
      (one_le_pow₀ (le_add_of_nonneg_right (zero_le_one.trans hk)))

theorem finiteSoundProfileLevelMajorant_step {C Clog Cder Ξ ΞA : ℝ} (N d k : ℕ)
    (hC : 1 ≤ C) (hClog : 0 ≤ Clog) (hCl : Clog+1 ≤ C) (hCa : Cder ≤ C)
    (hd : 101 ≤ d) (hΞ : 1 ≤ Ξ) (hΞA : 0 ≤ ΞA) :
    let L := finiteSoundProfileLevelMajorant C N d k
    let L' := finiteSoundProfileLevelMajorant C N d (k+1)
    let Q := (N:ℝ)+2
    Clog*Q^101*(L*Ξ)+1 ≤ L'*Ξ ∧ Cder*Q*(L*ΞA) ≤ L'*ΞA := by
  intro L L' Q
  let X := (N:ℝ)+(k:ℝ)+3
  have hL : 1 ≤ L := one_le_finiteSoundProfileLevelMajorant hC N d k
  have hQ : 1 ≤ Q := by dsimp only [Q]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hQX : Q ≤ X := by dsimp only [Q,X]; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hX := hQ.trans hQX
  have hQ₁ : Q ≤ X^d := by
    exact hQX.trans (by simpa only [pow_one] using pow_le_pow_right₀ hX (show 1 ≤ d by omega))
  have hQ₁₀₁ : Q^101 ≤ X^d :=
    (pow_le_pow_left₀ (zero_le_one.trans hQ) hQX _).trans (pow_le_pow_right₀ hX hd)
  have hL' : L ≤ (1+L)^d := (le_add_of_nonneg_left zero_le_one).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ 1+L) (show 1 ≤ d by omega))
  have hB : 1 ≤ X^d*(1+L)^d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX)
    (one_le_pow₀ (by linarith only [hL]))
  have hB₀ := zero_le_one.trans hB
  have hU : Clog*Q^101*(L*Ξ) ≤ Clog*(X^d*(1+L)^d*Ξ) := by
    calc
      _ = Clog*((Q^101*L)*Ξ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hQ₁₀₁ hL' (zero_le_one.trans hL) (pow_nonneg (zero_le_one.trans hX) _)) (zero_le_one.trans hΞ)) hClog
  have hV : 1 ≤ X^d*(1+L)^d*Ξ := one_le_mul_of_one_le_of_one_le hB hΞ
  constructor
  · calc
      _ ≤ Clog*(X^d*(1+L)^d*Ξ)+(X^d*(1+L)^d*Ξ) := add_le_add hU hV
      _ = (Clog+1)*(X^d*(1+L)^d*Ξ) := by ring
      _ ≤ C*(X^d*(1+L)^d*Ξ) := mul_le_mul_of_nonneg_right hCl (zero_le_one.trans hV)
      _ = L'*Ξ := by change _ = (C*X^d*(1+L)^d)*Ξ; ring
  · calc
      _ = (Cder*(Q*L))*ΞA := by ring
      _ ≤ (C*(X^d*(1+L)^d))*ΞA := mul_le_mul_of_nonneg_right
        (mul_le_mul hCa (mul_le_mul hQ₁ hL' (zero_le_one.trans hL) (pow_nonneg (zero_le_one.trans hX) _))
          (mul_nonneg (zero_le_one.trans hQ) (zero_le_one.trans hL)) (zero_le_one.trans hC)) hΞA
      _ = L'*ΞA := by change _ = (C*X^d*(1+L)^d)*ΞA; ring

/-- One pair of budgets on the real prefix. The retained time grades and
the normalized derivative arrays remain those of the same `P`. -/
def ClosedSoundProfilePrefix.CommonCostBound {T a R : ℝ} {N n : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading) (U UA : ℝ) : Prop :=
  1+P.A ≤ UA ∧ P.r ≤ Real.exp U ∧
    ∀ i ≤ n, ∀ j, P.meanCap i j ≤ Real.exp U ∧ P.oscillationCap i j ≤ Real.exp U

theorem ClosedSoundProfilePrefix.CommonCostBound.mono {T a R U UA V VA : ℝ} {N n : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    {P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading}
    (h : P.CommonCostBound U UA) (hU : U ≤ V) (hA : UA ≤ VA) : P.CommonCostBound V VA := by
  have hExp := Real.exp_le_exp.mpr hU
  exact ⟨h.1.trans hA,h.2.1.trans hExp,fun i hi j => let b := h.2.2 i hi j; ⟨b.1.trans hExp,b.2.trans hExp⟩⟩

/-- Advance the common budgets on the same update that inserts the new
mean, the transverse correction and the next longitudinal profile. -/
theorem ClosedSoundProfilePrefix.commonCostBound_advance {T a R U UA V VA : ℝ} {N n : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N n X normal K old φ amp leading)
    (Q : ClosedSoundProfilePrefix T a R N (n+1) X normal K old φ amp leading)
    {DM AM DK AK rK DP AP rP : ℝ}
    (h : P.CommonCostBound U UA) (hUV : U ≤ V) (hAU : UA ≤ VA)
    (hDM : DM ≤ Real.exp V) (hDK : DK ≤ Real.exp V) (hDP : DP ≤ Real.exp V)
    (hrK : rK ≤ Real.exp V) (hrP : rP ≤ Real.exp V)
    (hAM : 1+AM ≤ VA) (hAK : 1+AK ≤ VA) (hAP : 1+AP ≤ VA)
    (hQA : Q.A = max P.A (max AM (max AK AP))) (hQr : Q.r = max P.r (max rK rP))
    (hQM : Q.meanCap = Function.update (Function.update P.meanCap n (fun _ => DM)) (n+1) 0)
    (hQU : Q.oscillationCap = Function.update (Function.update P.oscillationCap n
      (fun j => P.oscillationCap n j+DK)) (n+1) (fun _ => DP)) : Q.CommonCostBound (V+1) VA := by
  obtain ⟨hA,hr,hCaps⟩ := P.advance_envelope Q hUV hAU h.1 h.2.1 h.2.2 hAM hAK hAP hrK hrP
    hDM hDK hDP hQA hQr hQM hQU
  exact ⟨hA,hr.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one)),hCaps⟩

end ChaplyginBlowup.Acoustic
