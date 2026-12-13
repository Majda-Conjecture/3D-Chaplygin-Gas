import ChaplyginBlowup.SoundProfileRadialCoefficientCost

/-! The two measured finite-profile multipliers and the correction
constant fit the same coefficient before evaluation at the frequency. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 7500000 in
/-- A common `Cⱼ` for the three physical radial terms in Section 6.5.
The logarithmic bound uses the same pre-frequency finite-profile cost. -/
theorem ClosedSoundProfilePrefix.physicalRadialCoefficient_le_of_commonCost
    {T a R Peak U UA C₀ Dφ Fd : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hU : 1 ≤ U) (hAU : UA ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hC₀ : 0 ≤ C₀) (hCost : P.CommonCostBound U UA)
    (hφ : 1+Dφ ≤ Real.exp U) (hFd : Fd ≤ Real.exp U) :
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let L := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
    let C := ((Finset.Icc 2 N).card:ℝ)*(L*Bword*weight 1 P.A P.r)
    let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
    let G₀ := 7+10*(L*N*(1+8*N))+144*C₀*N
    let K := 5+(3:ℝ)^16+Real.log G₀
    let c := Real.exp (K*U)
    0 < c ∧ Real.log c = K*U ∧ Fd+10*C*(1+Dφ) ≤ c ∧ 2*H ≤ c ∧ 6 ≤ c := by
  intro Bword L C H G₀ K c
  obtain ⟨_,hC,hH⟩ := P.radialCoefficientCosts_le_of_commonCost hU hAU hPeakU hC₀ hCost
  let Cbase := L*N*(1+8*N)
  let Mbase := 144*C₀*N
  have hCbase : 0 ≤ Cbase := by dsimp only [Cbase,L]; positivity
  have hMbase : 0 ≤ Mbase := by dsimp only [Mbase]; positivity
  have hG : 1 ≤ G₀ := by change 1 ≤ 7+10*Cbase+Mbase; linarith only [hCbase,hMbase]
  have hU₀ := zero_le_one.trans hU
  have hBig : G₀*Real.exp ((5+(3:ℝ)^16)*U) ≤ c := by
    have hPay : Real.log G₀ ≤ Real.log G₀*U := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hU (Real.log_nonneg hG)
    have hg : 0 < G₀ := zero_lt_one.trans_le hG
    calc
      _ = Real.exp (Real.log G₀+(5+(3:ℝ)^16)*U) := by rw [Real.exp_add,Real.exp_log hg]
      _ ≤ Real.exp (K*U) := Real.exp_le_exp.mpr (by dsimp only [K]; linarith only [hPay])
  have hUbig : Real.exp U ≤ Real.exp ((5+(3:ℝ)^16)*U) :=
    Real.exp_le_exp.mpr (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 5+3^16) hU₀)
  have h5big : Real.exp (5*U) ≤ Real.exp ((5+(3:ℝ)^16)*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) hU₀)
  have h4big : Real.exp ((4+(3:ℝ)^16)*U) ≤ Real.exp ((5+(3:ℝ)^16)*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) hU₀)
  have hLowerC : 0 ≤ C := by
    have hWord : 0 ≤ Bword := by
      dsimp only [Bword]
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        add_nonneg (P.caps_nonneg i j).1 (mul_nonneg hPeak (P.caps_nonneg i j).2))
    have hr := zero_le_one.trans P.radius_one_le
    dsimp only [C,L,weight]
    positivity
  have hError : Fd+10*C*(1+Dφ) ≤ (1+10*Cbase)*Real.exp ((5+(3:ℝ)^16)*U) := by
    have hFast : C*(1+Dφ) ≤ Cbase*Real.exp (5*U) := calc
      _ ≤ C*Real.exp U := mul_le_mul_of_nonneg_left hφ hLowerC
      _ ≤ (Cbase*Real.exp (4*U))*Real.exp U := mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc,← Real.exp_add,show 4*U+U = 5*U by ring]
    calc
      _ ≤ Real.exp U+10*(Cbase*Real.exp (5*U)) := by
        rw [mul_assoc]; exact add_le_add hFd (mul_le_mul_of_nonneg_left hFast (by norm_num))
      _ ≤ Real.exp ((5+(3:ℝ)^16)*U)+10*(Cbase*Real.exp ((5+(3:ℝ)^16)*U)) :=
        add_le_add hUbig (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5big hCbase) (by norm_num))
      _ = _ := by ring
  have hMean : 2*H ≤ Mbase*Real.exp ((4+(3:ℝ)^16)*U) :=
    (mul_le_mul_of_nonneg_left hH zero_le_two).trans_eq (by dsimp only [Mbase]; ring)
  have hExp : 1 ≤ Real.exp ((5+(3:ℝ)^16)*U) := Real.one_le_exp (by positivity)
  refine ⟨Real.exp_pos _,Real.log_exp _,hError.trans ?_,hMean.trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (show 1+10*Cbase ≤ G₀ by
      change 1+10*Cbase ≤ 7+10*Cbase+Mbase; linarith only [hMbase]) (Real.exp_nonneg _)).trans hBig
  · calc
      Mbase*Real.exp ((4+(3:ℝ)^16)*U) ≤ Mbase*Real.exp ((5+(3:ℝ)^16)*U) :=
        mul_le_mul_of_nonneg_left h4big hMbase
      _ ≤ G₀*Real.exp ((5+(3:ℝ)^16)*U) := mul_le_mul_of_nonneg_right
        (show Mbase ≤ G₀ by change Mbase ≤ 7+10*Cbase+Mbase; linarith only [hCbase]) (Real.exp_nonneg _)
      _ ≤ c := hBig
  · have hSix : 6 ≤ G₀ := by
      change 6 ≤ 7+10*Cbase+Mbase
      linarith only [hCbase,hMbase]
    exact hSix.trans ((le_mul_of_one_le_right (zero_le_one.trans hG) hExp).trans hBig)

end ChaplyginBlowup.Acoustic
