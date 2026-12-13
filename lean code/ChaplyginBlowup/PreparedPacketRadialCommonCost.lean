import ChaplyginBlowup.SoundProfileRadialCoefficientCost
import ChaplyginBlowup.PreparedPacketRadialFrequencyBudget

/-! The two actual radial integral factors have a common exponential
cost, while the packet radius and the mean radius remain distinct. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

/-- Bound the exact packet and mean-tail integral factors using their
own radii and the same time length. -/
theorem preparedPacket_radialFactors_le_of_commonBound
    {a T R r E : ℝ} (hE : 2 ≤ E) (ha : 1 < a)
    (hT : T ∈ Icc 0 E) (hR : R ∈ Icc 0 E) (hr : r ∈ Icc 0 E)
    (hWeight : (a-1)⁻¹ ≤ E) :
    let W := (ENNReal.ofReal T)^(3/4:ℝ)
    let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
    let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
    Bpkt.toReal ≤ E^5 ∧ Btail.toReal ≤ E^5 := by
  intro W Bpkt Btail
  have hE₁ : 1 ≤ E := one_le_two.trans hE
  have inverse : 0 ≤ (4*a-1)⁻¹ ∧ (4*a-1)⁻¹ ≤ (a-1)⁻¹ :=
    ⟨inv_nonneg.mpr (by linarith only [ha]),
      inv_anti₀ (sub_pos.mpr ha) (by linarith only [ha])⟩
  have time : W.toReal ≤ E := by
    rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hT.1]
    exact (Real.rpow_le_rpow hT.1 hT.2 (by norm_num : (0:ℝ) ≤ 3/4)).trans
      (Real.rpow_le_self_of_one_le hE₁ (by norm_num))
  have factor {x y : ℝ} (hx : x ∈ Icc 0 (E^3)) (hy : y ∈ Icc 0 (E^3)) :
      (ENNReal.ofReal x+W*(ENNReal.ofReal y)^(1/4:ℝ)).toReal ≤ E^5 := by
    apply ENNReal.toReal_add_le.trans
    rw [ENNReal.toReal_ofReal hx.1,ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow (ENNReal.ofReal y) (1/4:ℝ),ENNReal.toReal_ofReal hy.1]
    have root : y^(1/4:ℝ) ≤ E^3 :=
      (Real.rpow_le_rpow hy.1 hy.2 (by norm_num : (0:ℝ) ≤ 1/4)).trans
        (Real.rpow_le_self_of_one_le (one_le_pow₀ hE₁) (by norm_num))
    calc
      _ ≤ E^3+E*(E^3) := add_le_add hx.2
        (mul_le_mul time root (Real.rpow_nonneg hy.1 _) (zero_le_one.trans hE₁))
      _ ≤ E^4+E*(E^3) := add_le_add (pow_le_pow_right₀ hE₁ (by decide : 3 ≤ 4)) le_rfl
      _ = 2*E^4 := by ring
      _ ≤ E*E^4 := mul_le_mul_of_nonneg_right hE (pow_nonneg (zero_le_one.trans hE₁) _)
      _ = E^5 := by ring
  have packet : 2*r ∈ Icc 0 (E^3) := ⟨mul_nonneg (by norm_num) hr.1,calc
    _ ≤ 2*E := mul_le_mul_of_nonneg_left hr.2 (by norm_num)
    _ ≤ E*E := mul_le_mul_of_nonneg_right hE (zero_le_one.trans hE₁)
    _ = E^2 := (pow_two _).symm
    _ ≤ E^3 := pow_le_pow_right₀ hE₁ (by decide)⟩
  have tail {b : ℝ} (hb : b ∈ Icc 0 E) : R*(1+b) ∈ Icc 0 (E^3) :=
    ⟨mul_nonneg hR.1 (add_nonneg zero_le_one hb.1),calc
      _ ≤ E*(E+E) := mul_le_mul hR.2 (add_le_add hE₁ hb.2)
        (add_nonneg zero_le_one hb.1) (zero_le_one.trans hE₁)
      _ = 2*E^2 := by ring
      _ ≤ E*E^2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
      _ = E^3 := by ring⟩
  refine ⟨factor packet packet,?_⟩
  simpa only [Btail,ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg hR.1 (add_nonneg zero_le_one inverse.1)) (by norm_num : (0:ℝ) ≤ 1/4)] using
    factor (tail ⟨inv_nonneg.mpr (sub_nonneg.mpr ha.le),hWeight⟩)
      (tail ⟨inverse.1,inverse.2.trans hWeight⟩)

/-- A single frequency gate pays the two exact radial factors. -/
theorem preparedPacket_radialErrorThreshold_of_commonBound
    {a T R r E E₀ M₀ ε freq : ℝ} (hE : 100 ≤ E) (ha : 1 < a)
    (hT : T ∈ Icc 0 E) (hR : R ∈ Icc 0 E) (hr : r ∈ Icc 0 E)
    (hWeight : (a-1)⁻¹ ≤ E) (hε : 0 < ε) (hεE : ε⁻¹ ≤ E)
    (hError : E₀ ≤ E^6) (hMean : M₀ ≤ E^6) (hPay : E^14 ≤ freq) :
    let W := (ENNReal.ofReal T)^(3/4:ℝ)
    let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
    let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+
      W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
    8*(E₀*Bpkt.toReal+M₀*Btail.toReal)/ε ≤ freq := by
  intro W Bpkt Btail
  have factors := preparedPacket_radialFactors_le_of_commonBound
    ((by norm_num : (2:ℝ) ≤ 100).trans hE) ha hT hR hr hWeight
  have hE₁ : 1 ≤ E := (by norm_num : (1:ℝ) ≤ 100).trans hE
  calc
    _ ≤ 8*(E^6*E^5+E^6*E^5)/ε := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hError factors.1 ENNReal.toReal_nonneg (pow_nonneg (zero_le_one.trans hE₁) _))
        (mul_le_mul hMean factors.2 ENNReal.toReal_nonneg (pow_nonneg (zero_le_one.trans hE₁) _)))
        (by norm_num)) hε.le
    _ = (16*E^11)*ε⁻¹ := by ring
    _ ≤ (16*E^11)*E := mul_le_mul_of_nonneg_left hεE (by positivity)
    _ = 16*E^12 := by ring
    _ ≤ E*E^12 := mul_le_mul_of_nonneg_right
      ((by norm_num : (16:ℝ) ≤ 100).trans hE) (pow_nonneg (zero_le_one.trans hE₁) _)
    _ = E^13 := by ring
    _ ≤ E^14 := pow_le_pow_right₀ hE₁ (by decide)
    _ ≤ freq := hPay

/-- The actual first-order and mean-tail coefficient polynomials have
fixed degree in a common bound. -/
theorem preparedPacket_radialCoefficients_le_of_commonBound
    {E F Da C Dφ Cmass d V Kc H : ℝ} (hE : 100 ≤ E) (hd : 0 < d)
    (hF : F ∈ Icc 0 E) (hDa : Da ∈ Icc 0 E) (hC : C ∈ Icc 0 E)
    (hDφ : Dφ ∈ Icc 0 E) (hMass : Cmass ∈ Icc 0 E) (hdE : d⁻¹ ≤ E)
    (hV : V ∈ Icc 0 E) (hKc : Kc ∈ Icc 0 E) (hH : H ∈ Icc 0 E) :
    (2*(F*Da)+15*C*(1+Dφ)+Cmass/d) ∈ Icc 0 (E^6) ∧
      (5+(1+V+Kc)/d+Kc*(1+V)/d^2)*H ∈ Icc 0 (E^6) := by
  have hE₁ : 1 ≤ E := (by norm_num : (1:ℝ) ≤ 100).trans hE
  have tail : 2*(F*Da)+15*C*(1+Dφ)+Cmass/d ≤ E^6 := calc
    _ ≤ 2*(E*E)+15*E*(E+E)+E*E := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul hF.2 hDa.2 hDa.1 (zero_le_one.trans hE₁)) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left hC.2 (by norm_num)) (add_le_add hE₁ hDφ.2)
        (add_nonneg zero_le_one hDφ.1) (by positivity)))
      (by rw [div_eq_mul_inv]; exact mul_le_mul hMass.2 hdE (inv_nonneg.mpr hd.le) (zero_le_one.trans hE₁))
    _ = 33*E^2 := by ring
    _ ≤ E*E^2 := mul_le_mul_of_nonneg_right ((by norm_num : (33:ℝ) ≤ 100).trans hE) (sq_nonneg _)
    _ = E^3 := by ring
    _ ≤ E^6 := pow_le_pow_right₀ hE₁ (by decide)
  have reciprocal : (1+V+Kc)/d ≤ 3*E^4 := calc
    _ ≤ (E+E+E)*E := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (add_le_add (add_le_add hE₁ hV.2) hKc.2) hdE
        (inv_nonneg.mpr hd.le) (by positivity)
    _ = 3*E^2 := by ring
    _ ≤ 3*E^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE₁ (by decide)) (by norm_num)
  have reciprocalSquare : Kc*(1+V)/d^2 ≤ 2*E^4 := calc
    _ ≤ (E*(E+E))*E^2 := by
      rw [div_eq_mul_inv,← inv_pow]
      exact mul_le_mul (mul_le_mul hKc.2 (add_le_add hE₁ hV.2)
        (add_nonneg zero_le_one hV.1) (zero_le_one.trans hE₁))
        (pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hdE 2) (sq_nonneg _) (by positivity)
    _ = 2*E^4 := by ring
  have mean : (5+(1+V+Kc)/d+Kc*(1+V)/d^2)*H ≤ E^6 := calc
    _ ≤ (5*E^4+3*E^4+2*E^4)*E := mul_le_mul
      (add_le_add (add_le_add
        (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 5) (one_le_pow₀ hE₁))
        reciprocal) reciprocalSquare) hH.2 hH.1 (by positivity)
    _ = 10*E^5 := by ring
    _ ≤ E*E^5 := mul_le_mul_of_nonneg_right
      ((by norm_num : (10:ℝ) ≤ 100).trans hE) (pow_nonneg (zero_le_one.trans hE₁) _)
    _ = E^6 := by ring
  exact ⟨⟨by have := hF.1; have := hDa.1; have := hC.1; have := hDφ.1; have := hMass.1; positivity,tail⟩,
    ⟨by have := hV.1; have := hKc.1; have := hH.1; positivity,mean⟩⟩

end ChaplyginBlowup.Acoustic

/-! Absorb the slow interior and exterior radial coefficients in the
same pre-frequency exponential budget of the completed prefix. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 11500000 in
theorem ClosedSoundProfilePrefix.radialRemainderCosts_le_exp
    {T a R Peak U UA C₀ FD Dφ Cd G Bpkt Btail : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (hU : 1 ≤ U) (hAU : UA ≤ U) (hPeakU : Peak ≤ Real.exp U)
    (hC₀ : 0 ≤ C₀) (hCost : P.CommonCostBound U UA)
    (hDφ : 0 ≤ Dφ)
    (hP : 0 ≤ Bpkt) (hQ : 0 ≤ Btail) :
    let L := ‖soundFibreEquiv.symm.toContinuousLinearMap‖
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let C := ((Finset.Icc 2 N).card:ℝ)*(L*Bword*weight 1 P.A P.r)
    let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
    let G₀ := 3+15*(L*N*(1+8*N))+72*C₀*N
    let E₀ := 2*FD+15*C*(1+Dφ)+Cd
    let M₀ := G*H
    FD ≤ Real.exp U → 1+Dφ ≤ Real.exp U → Cd ≤ Real.exp U → G ≤ Real.exp U →
    Bpkt ≤ Real.exp U → Btail ≤ Real.exp U →
    E₀*Bpkt+M₀*Btail ≤ Real.exp (((6+(3:ℝ)^16)+Real.log G₀)*U) := by
  intro L Bword C H G₀ E₀ M₀ hFd hPhi hMass hGin hPkt hTail
  obtain ⟨_,hC,hH⟩ := P.radialCoefficientCosts_le_of_commonCost hU hAU hPeakU hC₀ hCost
  let Kc := L*N*(1+8*N)
  let Kh := 72*C₀*N
  let W : ℝ := 6+3^16
  have hL : 0 ≤ L := norm_nonneg _
  have hKc : 0 ≤ Kc := by dsimp only [Kc]; positivity
  have hKh : 0 ≤ Kh := by dsimp only [Kh]; positivity
  have hW : 6 ≤ W := le_add_of_nonneg_right (by norm_num : 0 ≤ (3:ℝ)^16)
  have hU₀ := zero_le_one.trans hU
  have hExp (x y : ℝ) (hxy : x ≤ y) : Real.exp (x*U) ≤ Real.exp (y*U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hU₀)
  have hEx (x y : ℝ) : Real.exp (x*U)*Real.exp (y*U) = Real.exp ((x+y)*U) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE : E₀ ≤ (3+15*Kc)*Real.exp (5*U) := by
    have hExpU : Real.exp U ≤ Real.exp (5*U) := by simpa only [one_mul] using hExp 1 5 (by norm_num)
    have hMid : 15*C*(1+Dφ) ≤ 15*Kc*Real.exp (5*U) := by
      calc
        _ ≤ 15*(Kc*Real.exp (4*U))*Real.exp U :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num)) hPhi (by positivity) (by positivity)
        _ = _ := by
          have he : Real.exp (4*U)*Real.exp U = Real.exp (5*U) := by
            convert hEx 4 1 using 1 <;> ring_nf
          rw [← he]
          ring
    calc
      _ ≤ 2*Real.exp (5*U)+15*Kc*Real.exp (5*U)+Real.exp (5*U) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hFd.trans hExpU) zero_le_two) hMid) (hMass.trans hExpU)
      _ = _ := by ring
  have hM : M₀*Btail ≤ Kh*Real.exp (W*U) := by
    calc
      _ = (G*Btail)*H := by dsimp only [M₀]; ring
      _ ≤ (Real.exp U*Real.exp U)*(Kh*Real.exp ((4+(3:ℝ)^16)*U)) := by
        have hSum : 0 ≤ ∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1) :=
          sum_nonneg fun i _ => add_nonneg (P.caps_nonneg i 0).1 (P.caps_nonneg i 1).1
        have hr := zero_le_one.trans P.radius_one_le
        have hH₀ : 0 ≤ H := by dsimp only [H,weight]; positivity
        exact mul_le_mul (mul_le_mul hGin hTail hQ (Real.exp_nonneg _)) hH hH₀ (by positivity)
      _ = _ := by
        rw [mul_left_comm (Real.exp U*Real.exp U) Kh,← Real.exp_add,← Real.exp_add]
        congr 2
        dsimp only [W]
        ring
  have hEprod : E₀*Bpkt ≤ (3+15*Kc)*Real.exp (W*U) := by
    calc
      _ ≤ ((3+15*Kc)*Real.exp (5*U))*Real.exp U := mul_le_mul hE hPkt hP (by positivity)
      _ = (3+15*Kc)*Real.exp (6*U) := by
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hExp 6 W hW) (by positivity)
  have hG₀ : 1 ≤ G₀ := by
    change 1 ≤ 3+15*Kc+Kh
    nlinarith only [hKc,hKh]
  calc
    _ ≤ (3+15*Kc)*Real.exp (W*U)+Kh*Real.exp (W*U) := add_le_add hEprod hM
    _ = G₀*Real.exp (W*U) := by change _ = (3+15*Kc+Kh)*Real.exp (W*U); ring
    _ = Real.exp (Real.log G₀+W*U) := by rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le hG₀)]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have h := le_mul_of_one_le_right (Real.log_nonneg hG₀) hU
      change Real.log G₀+W*U ≤ (W+Real.log G₀)*U
      linarith only [h])

end ChaplyginBlowup.Acoustic
