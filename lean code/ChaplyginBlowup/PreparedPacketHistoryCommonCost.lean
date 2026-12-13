import ChaplyginBlowup.PreparedPacketHistoryAfterCorrection
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost

/-! The actual oscillatory and mean history costs of the same finite prefix
are bounded before the new frequency is chosen. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight
open Sobolev (angularFourierFactor angularFourierFactor_pos)

set_option maxHeartbeats 11000000 in
theorem ClosedSoundProfilePrefix.historyCosts_le_exp_of_commonCost
    {T a R U UA G D : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hU : 1 ≤ U) (hAU : UA ≤ U) (hCommon : P.CommonCostBound U UA)
    (hD : 0 ≤ D) (hGcap : G ≤ Real.exp U) (hDcap : D ≤ Real.exp U) (q : ℕ) :
    let B := (2:ℝ)^15*P.A
    let L := G*(D*(4*(4*P.r))+2)*Real.exp B
    let Hfourier := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))
    let C (H : ℝ) := Hfourier*(H*(4*P.r)*Real.exp B)*weight q B (max 1 L)
    let M := (2:ℝ)^(q+1)*(2:ℝ)^q
    let shift := (q:ℝ)+(q.factorial:ℝ)^2+(q:ℝ)^16
    let κ := Hfourier+6+(2:ℝ)^15+shift*(21+(2:ℝ)^15)+(N:ℝ)+M*(2:ℝ)^q
    M*(2:ℝ)^q*(∑ i ∈ Finset.Icc 1 N,C (P.oscillationCap i 0)) ≤ Real.exp (κ*U) ∧
      M*(2:ℝ)^q*(∑ i ∈ Finset.Icc 2 (N-1),C (P.meanCap i 0)) ≤ Real.exp (κ*U) := by
  intro B L Hfourier C M shift κ
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hR : 0 ≤ P.r := zero_le_one.trans P.radius_one_le
  have hRadius := hCommon.2.1
  have hA : P.A ≤ U := (le_add_of_nonneg_left zero_le_one).trans (hCommon.1.trans hAU)
  have hBE : B ≤ 2^15*U := mul_le_mul_of_nonneg_left hA (by positivity)
  have hExpB := Real.exp_le_exp.mpr hBE
  have hExp : 1 ≤ Real.exp U := Real.one_le_exp hU₀
  have hExpTwo : Real.exp U*Real.exp U = Real.exp (2*U) := by
    rw [← Real.exp_add,two_mul]
  have hConst {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c*U) :=
    (le_mul_of_one_le_right hc hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hDterm : D*(4*(4*P.r))+2 ≤ 18*Real.exp (2*U) := calc
    _ = 16*(D*P.r)+2 := by ring
    _ ≤ 16*(Real.exp U*Real.exp U)+2*(Real.exp U*Real.exp U) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul hDcap hRadius hR (Real.exp_nonneg _)) (by norm_num))
        (le_mul_of_one_le_right zero_le_two (one_le_mul_of_one_le_of_one_le hExp hExp))
    _ = _ := by rw [← hExpTwo]; ring
  have hL : L ≤ Real.exp ((21+(2:ℝ)^15)*U) := calc
    _ ≤ Real.exp U*(18*Real.exp (2*U))*Real.exp (2^15*U) := by
      dsimp only [L]
      exact mul_le_mul (mul_le_mul hGcap hDterm (by positivity) (Real.exp_nonneg _))
        hExpB (by positivity) (by positivity)
    _ ≤ Real.exp U*(Real.exp (18*U)*Real.exp (2*U))*Real.exp (2^15*U) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hConst (by norm_num)) (Real.exp_nonneg _)) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring
  let V := (21+(2:ℝ)^15)*U
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le (by norm_num) hU
  have hBV : B ≤ V := hBE.trans (mul_le_mul_of_nonneg_right (by norm_num) hU₀)
  have hW : weight q B (max 1 L) ≤ Real.exp (shift*V) :=
    weight_le_exp_of_parameter_bounds hV hBV (zero_le_one.trans (le_max_left _ _))
      (max_le (Real.one_le_exp (zero_le_one.trans hV)) hL) q
  let k := Hfourier+6+(2:ℝ)^15+shift*(21+(2:ℝ)^15)
  have hCC {H : ℝ} (hH : 0 ≤ H) (hHcap : H ≤ Real.exp U) : C H ≤ Real.exp (k*U) := calc
    _ ≤ Real.exp (Hfourier*U)*
        (Real.exp U*(Real.exp (4*U)*Real.exp U)*Real.exp (2^15*U))*Real.exp (shift*V) := by
      have hFourier : 0 ≤ Hfourier := Real.sqrt_nonneg _
      have hR₄ : 4*P.r ≤ Real.exp (4*U)*Real.exp U :=
        mul_le_mul (hConst (by norm_num)) hRadius hR (Real.exp_nonneg _)
      have hHR : H*(4*P.r)*Real.exp B ≤
          Real.exp U*(Real.exp (4*U)*Real.exp U)*Real.exp (2^15*U) :=
        mul_le_mul (mul_le_mul hHcap hR₄ (by positivity) (Real.exp_nonneg _)) hExpB
          (by positivity) (by positivity)
      dsimp only [C]
      exact mul_le_mul (mul_le_mul (hConst hFourier) hHR (by positivity) (Real.exp_nonneg _)) hW
        (by dsimp only [weight]; positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      dsimp only [V,k]
      ring
  have bound (s : Finset ℕ) (hs : s.card ≤ N) (H : ℕ → ℝ)
      (hH : ∀ i ∈ s, 0 ≤ H i ∧ H i ≤ Real.exp U) :
      M*(2:ℝ)^q*(∑ i ∈ s,C (H i)) ≤ Real.exp (κ*U) := calc
    _ ≤ M*(2:ℝ)^q*((N:ℝ)*Real.exp (k*U)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [M]; positivity)
      calc
        _ ≤ ∑ _i ∈ s, Real.exp (k*U) := sum_le_sum fun i hi => hCC (hH i hi).1 (hH i hi).2
        _ = (s.card:ℝ)*Real.exp (k*U) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.exp_nonneg _)
    _ ≤ Real.exp ((M*(2:ℝ)^q)*U)*(Real.exp ((N:ℝ)*U)*Real.exp (k*U)) :=
      mul_le_mul (hConst (by dsimp only [M]; positivity))
        (mul_le_mul_of_nonneg_right (hConst (Nat.cast_nonneg _)) (Real.exp_nonneg _))
        (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; dsimp only [κ,k]; ring
  constructor
  · apply bound (Icc 1 N) (by rw [Nat.card_Icc]; omega) (fun i => P.oscillationCap i 0)
    intro i hi
    exact ⟨(P.caps_nonneg i 0).2,(hCommon.2.2 i (Finset.mem_Icc.mp hi).2 0).2⟩
  · apply bound (Icc 2 (N-1)) (by rw [Nat.card_Icc]; omega) (fun i => P.meanCap i 0)
    intro i hi
    exact ⟨(P.caps_nonneg i 0).1,(hCommon.2.2 i ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)) 0).1⟩

/-- The old-window costs can join the packet frequency threshold. The old
oscillation amplitude still satisfies its own logarithmic smallness condition. -/
theorem exists_preparedPacket_historyFrequencyGate (q : ℕ) (Lhist : ℝ) :
    let M := (2:ℝ)^(q+1)*(2:ℝ)^q
    let W := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
    ∃ Lhistory : ℝ, 1 ≤ Lhistory ∧
      ∀ {Ξ freq cost : ℝ}, 1 ≤ Ξ → 0 < freq → Lhistory*Ξ ≤ Real.log freq → cost ≤ Lhist*Ξ →
        4 ≤ freq ∧ cost ≤ (1/4:ℝ)*Real.log freq ∧ M*W/angularFourierFactor ≤ freq ∧
        ∀ {α : ℝ}, Real.log α+((q:ℝ)+2)*Real.log freq ≤ -(Lhist*Ξ) →
          cost+Real.log α+(q:ℝ)*Real.log freq ≤ -2*Real.log freq := by
  intro M W
  let C := M*W/angularFourierFactor
  let Lhistory := max (max 1 (Real.log 4)) (max (4*Lhist) (Real.log C))
  have hOne : 1 ≤ Lhistory := (le_max_left _ _).trans (le_max_left _ _)
  have hFour : Real.log 4 ≤ Lhistory := (le_max_right _ _).trans (le_max_left _ _)
  have hHist : 4*Lhist ≤ Lhistory := (le_max_left _ _).trans (le_max_right _ _)
  have hConst : Real.log C ≤ Lhistory := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := by
    dsimp only [C,M,W]
    exact div_pos (by positivity) angularFourierFactor_pos
  refine ⟨Lhistory,hOne,?_⟩
  intro Ξ freq cost hΞ hf hGate hCost
  have hGate₀ : Lhistory ≤ Real.log freq := (le_mul_of_one_le_right (zero_le_one.trans hOne) hΞ).trans hGate
  have hFourPay : (4:ℝ) ≤ freq := (Real.log_le_log_iff (by norm_num) hf).mp (hFour.trans hGate₀)
  have hConstPay : C ≤ freq := (Real.log_le_log_iff hC hf).mp (hConst.trans hGate₀)
  have hTail := (mul_le_mul_of_nonneg_right hHist (zero_le_one.trans hΞ)).trans hGate
  refine ⟨hFourPay,by linarith only [hTail,hCost],hConstPay,?_⟩
  intro α hAmplitude
  nlinarith only [hAmplitude,hCost]

end ChaplyginBlowup.Acoustic
