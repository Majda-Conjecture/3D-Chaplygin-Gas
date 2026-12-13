import ChaplyginBlowup.PreparedPacketPhysicalCurvatureFromPrefix
import ChaplyginBlowup.SoundProfileClosedNewtonResidualCost

/-! The signed physical Hessian uses the actual second sound profile.
Its slow Hessian remainder has an exponential cost before choosing frequency. -/

noncomputable section

open Set Finset ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 13500000 in
theorem ClosedSoundProfilePrefix.signedEnthalpyRemainderCost_le_exp
    {T w R U UA Peak D B B₁ B₂ F F₁ C₀ C₁ C₂ : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState}
    {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp leading)
    (hN : 2 ≤ N) (hU : 1 ≤ U) (hAU : UA ≤ U) (hCommon : P.CommonCostBound U UA)
    (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hD : 0 ≤ D ∧ D ≤ Real.exp U) (hB : 0 ≤ B ∧ B ≤ Real.exp U)
    (hB₁ : 0 ≤ B₁ ∧ B₁ ≤ Real.exp U) (hB₂ : 0 ≤ B₂ ∧ B₂ ≤ Real.exp U)
    (hF : 0 ≤ F ∧ F ≤ Real.exp U) (hF₁ : 0 ≤ F₁ ∧ F₁ ≤ Real.exp U)
    (hC₀ : 0 ≤ C₀ ∧ C₀ ≤ Real.exp U) (hC₁ : 0 ≤ C₁ ∧ C₁ ≤ Real.exp U)
    (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ Real.exp U) :
    let L := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖
    let Cw := L*(16*weight 2 P.A P.r)
    let M := Cw*P.meanCap 2 0
    let C := Cw*(1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j))
    let J := ((Finset.Icc 3 N).card:ℝ)
    let R₀ := M+J*C
    let R₁ := M+J*C*D
    let R₂ := M+J*2*C*D^2
    let G := 2*(2*Real.pi)*F
    let Rlead := F*(2*B₁*D+B*D^2)+G*B₂
    let D₀ := B*G+R₀
    let D₁ := G*B₁+B*F*D+R₁
    let D₂ := C₂+(B*F₁*D^2+2*Rlead)+R₂
    let Cerr := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    let κ := 20+(2:ℝ)^16+16*L*(1+8*N)+4*Real.pi+N
    0 ≤ Cerr ∧ Cerr ≤ Real.exp ((17*κ)*U) := by
  intro L Cw M C J R₀ R₁ R₂ G Rlead D₀ D₁ D₂ Cerr κ
  have hU₀ := zero_le_one.trans hU
  have hL : 0 ≤ L := norm_nonneg _
  have hPi := Real.pi_pos.le
  have hr := zero_le_one.trans P.radius_one_le
  have hA : P.A ≤ U := (le_add_of_nonneg_left zero_le_one).trans (hCommon.1.trans hAU)
  have hConst {c : ℝ} (hc : 0 ≤ c) : c ≤ Real.exp (c*U) :=
    (le_mul_of_one_le_right hc hU).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  let V := κ*U
  let E := Real.exp V
  have hκ : (4:ℝ) ≤ κ := by
    dsimp only [κ]
    have hNonneg : 0 ≤ (2:ℝ)^16+16*L*(1+8*N)+4*Real.pi+N := by positivity
    linarith only [hNonneg]
  have hκ₁ : 1 ≤ κ := (by norm_num : (1:ℝ) ≤ 4).trans hκ
  have hcap {s : ℝ} (hs : s ≤ κ) : Real.exp (s*U) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs hU₀)
  have hUE : Real.exp U ≤ E := by simpa only [one_mul] using hcap hκ₁
  have hE₄ : 4 ≤ E := (hConst (by norm_num : (0:ℝ) ≤ 4)).trans (hcap hκ)
  have hE₂ : 2 ≤ E := (by norm_num : (2:ℝ) ≤ 4).trans hE₄
  have hE := one_le_two.trans hE₂
  have hE₀ := zero_le_one.trans hE
  let W := 1+∑ i ∈ Icc 1 N, ∑ j ∈ range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
  have hW₀ : 0 ≤ W := add_nonneg zero_le_one (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    add_nonneg (P.caps_nonneg i j).1 (mul_nonneg hPeak (P.caps_nonneg i j).2))
  have hExpTwo : Real.exp U*Real.exp U = Real.exp (2*U) := by rw [← Real.exp_add,two_mul]
  have hExpU₂ : Real.exp U ≤ Real.exp (2*U) := Real.exp_le_exp.mpr (by linarith only [hU])
  have hW : W ≤ (1+8*(N:ℝ))*Real.exp (2*U) := calc
    _ ≤ Real.exp (2*U)+∑ _i ∈ Icc 1 N, ∑ _j ∈ range 4, 2*Real.exp (2*U) := by
      refine add_le_add (Real.one_le_exp (by positivity)) (sum_le_sum fun i hi => sum_le_sum fun j _ => ?_)
      obtain ⟨hm,ho⟩ := hCommon.2.2 i (Finset.mem_Icc.mp hi).2 j
      rw [two_mul]
      exact add_le_add (hm.trans hExpU₂)
        ((mul_le_mul hPeakU ho (P.caps_nonneg i j).2 (Real.exp_nonneg _)).trans_eq hExpTwo)
    _ = _ := by simp only [sum_const,card_range,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hw₂ : weight 2 P.A P.r ≤ Real.exp ((6+(2:ℝ)^16)*U) := by
    have hFact : (Nat.factorial 2:ℝ) = 2 := by norm_num [Nat.factorial]
    simpa only [hFact,Nat.cast_ofNat,show (2:ℝ)+2^2 = 6 by norm_num] using
      (weight_le_exp_of_parameter_bounds hU hA hr hCommon.2.1 2)
  have hCw₀ : 0 ≤ Cw := by dsimp only [Cw,weight]; positivity
  have hCpos : 0 ≤ C := mul_nonneg hCw₀ hW₀
  have hMpos : 0 ≤ M := mul_nonneg hCw₀ (P.caps_nonneg 2 0).1
  have hJpos : 0 ≤ J := Nat.cast_nonneg _
  let Kc := 16*L*(1+8*(N:ℝ))
  have hKc : 0 ≤ Kc := by dsimp only [Kc]; positivity
  have hRest : Kc+(8+(2:ℝ)^16) ≤ κ := by
    have hz : 0 ≤ 4*Real.pi+(N:ℝ) := by positivity
    dsimp only [Kc,κ]
    linarith only [hz]
  have hCcap (x : ℝ) (hx : 0 ≤ x) (hxc : x ≤ (1+8*(N:ℝ))*Real.exp (2*U)) :
      Cw*x ≤ E := calc
    _ ≤ (L*(16*Real.exp ((6+(2:ℝ)^16)*U)))*((1+8*(N:ℝ))*Real.exp (2*U)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw₂ (by norm_num)) hL)
        hxc hx (by positivity)
    _ = Kc*(Real.exp ((6+(2:ℝ)^16)*U)*Real.exp (2*U)) := by dsimp only [Kc]; ring
    _ ≤ Real.exp (Kc*U)*(Real.exp ((6+(2:ℝ)^16)*U)*Real.exp (2*U)) :=
      mul_le_mul_of_nonneg_right (hConst hKc) (by positivity)
    _ = Real.exp ((Kc+(8+(2:ℝ)^16))*U) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := hcap hRest
  have hCmax : C ≤ E := hCcap W hW₀ hW
  have hCount : 1 ≤ 1+8*(N:ℝ) := le_add_of_nonneg_right (by positivity)
  have hMmax : M ≤ E := hCcap (P.meanCap 2 0) (P.caps_nonneg 2 0).1
    (((hCommon.2.2 2 hN 0).1.trans hExpU₂).trans (le_mul_of_one_le_left (Real.exp_nonneg _) hCount))
  have hJmax : J ≤ E := by
    have hCard : J ≤ N := by
      dsimp only [J]
      exact_mod_cast (show (Finset.Icc 3 N).card ≤ N by rw [Nat.card_Icc]; omega)
    have hNκ : (N:ℝ) ≤ κ := by
      dsimp only [κ]
      exact le_add_of_nonneg_left (by positivity)
    exact (hCard.trans (hConst (Nat.cast_nonneg N))).trans (hcap hNκ)
  have hPeriod : 2*(2*Real.pi) ≤ E := by
    have hPiκ : 4*Real.pi ≤ κ := by
      dsimp only [κ]
      linarith only [show 0 ≤ 20+(2:ℝ)^16+16*L*(1+8*N)+N by positivity]
    rw [show 2*(2*Real.pi) = 4*Real.pi by ring]
    exact (hConst (by positivity)).trans (hcap hPiκ)
  have lo {x : ℝ} (hx : x ≤ Real.exp U) : x ≤ E^1 := by simpa only [pow_one] using hx.trans hUE
  have atom {x : ℝ} (hx : x ≤ E) : x ≤ E^1 := by simpa only [pow_one] using hx
  have mulCap {x y : ℝ} {i j : ℕ} (hy : 0 ≤ y) (hx : x ≤ E^i) (h : y ≤ E^j) : x*y ≤ E^(i+j) :=
    (mul_le_mul hx h hy (pow_nonneg hE₀ _)).trans_eq (pow_add E i j).symm
  have addCap {x y : ℝ} {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hx : x ≤ E^i) (hy : y ≤ E^j) :
      x+y ≤ E^(k+1) := calc
    _ ≤ E^k+E^k := add_le_add (hx.trans (pow_le_pow_right₀ hE hi)) (hy.trans (pow_le_pow_right₀ hE hj))
    _ = E^k*2 := by ring
    _ ≤ E^k*E := mul_le_mul_of_nonneg_left hE₂ (pow_nonneg hE₀ _)
    _ = _ := (pow_succ E k).symm
  have hDp := hD.1
  have hBp := hB.1
  have hB₁p := hB₁.1
  have hB₂p := hB₂.1
  have hFp := hF.1
  have hF₁p := hF₁.1
  have hC₀p := hC₀.1
  have hC₁p := hC₁.1
  have hC₂p := hC₂.1
  have hG₀ : 0 ≤ G := by dsimp only [G]; positivity
  have hGE : G ≤ E^2 := mulCap hF.1 (atom hPeriod) (lo hF.2)
  have hR₀ : R₀ ≤ E^3 := addCap (by decide) (by decide) (atom hMmax) (mulCap hCpos (atom hJmax) (atom hCmax))
  have hR₁ : R₁ ≤ E^4 := addCap (by decide) (by decide) (atom hMmax)
    (mulCap hD.1 (mulCap hCpos (atom hJmax) (atom hCmax)) (lo hD.2))
  have hSqD : D^2 ≤ E^2 := by rw [pow_two D]; exact mulCap hD.1 (lo hD.2) (lo hD.2)
  have hR₂ : R₂ ≤ E^6 := addCap (by decide) (by decide) (atom hMmax)
    (mulCap (sq_nonneg D) (mulCap hCpos (mulCap zero_le_two (atom hJmax) (atom hE₂)) (atom hCmax)) hSqD)
  have hPart : 2*B₁*D+B*D^2 ≤ E^4 := addCap (by decide) (by decide)
    (mulCap hD.1 (mulCap hB₁.1 (atom hE₂) (lo hB₁.2)) (lo hD.2))
    (mulCap (sq_nonneg D) (lo hB.2) hSqD)
  have hPart₀ : 0 ≤ 2*B₁*D+B*D^2 := by positivity
  have hRl₀ : 0 ≤ Rlead := by dsimp only [Rlead]; positivity
  have hRl : Rlead ≤ E^6 := addCap (by decide) (by decide)
    (mulCap hPart₀ (lo hF.2) hPart) (mulCap hB₂.1 hGE (lo hB₂.2))
  have hD₀ : D₀ ≤ E^4 := addCap (by decide) (by decide) (mulCap hG₀ (lo hB.2) hGE) hR₀
  have hD₁ : D₁ ≤ E^5 := addCap (by decide) (by decide)
    (addCap (k := 3) (by decide) (by decide) (mulCap hB₁.1 hGE (lo hB₁.2))
      (mulCap hD.1 (mulCap hF.1 (lo hB.2) (lo hF.2)) (lo hD.2))) hR₁
  have hD₂ : D₂ ≤ E^10 := addCap (by decide) (by decide)
    (addCap (k := 8) (by decide) (by decide) (lo hC₂.2)
      (addCap (k := 7) (by decide) (by decide)
        (mulCap (sq_nonneg D) (mulCap hF₁.1 (lo hB.2) (lo hF₁.2)) hSqD)
        (mulCap hRl₀ (atom hE₂) hRl))) hR₂
  have hD₂₀ : 0 ≤ D₂ := by dsimp only [D₂,R₂]; positivity
  have hD₁₀ : 0 ≤ D₁ := by dsimp only [D₁,R₁]; positivity
  have hSlow₀ : 0 ≤ Rlead+R₂ := by dsimp only [R₂]; positivity
  have hCE : Cerr ≤ E^17 := by
    apply addCap (i := 16) (j := 10) (k := 16) (by decide) (by decide)
    · apply addCap (i := 15) (j := 7) (k := 15) (by decide) (by decide)
      · exact addCap (i := 8) (j := 14) (k := 14) (by decide) (by decide)
          (mulCap hSlow₀ (lo hC₀.2)
            (addCap (k := 6) (by decide) (by decide) hRl hR₂)) (mulCap hD₂₀ hD₀ hD₂)
      · exact mulCap hD₁₀ (mulCap hC₁.1 (atom hE₂) (lo hC₁.2)) hD₁
    · rw [pow_two D₁]; exact mulCap hD₁₀ hD₁ hD₁
  refine ⟨?_,hCE.trans_eq ?_⟩
  · dsimp only [Cerr,R₂,D₀,R₀]; positivity
  · rw [← Real.exp_nat_mul V 17]
    congr 1
    dsimp only [V]
    ring

end ChaplyginBlowup.Acoustic
