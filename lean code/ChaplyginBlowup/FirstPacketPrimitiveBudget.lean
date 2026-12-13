import ChaplyginBlowup.FirstPacketCylinderVolumeCost
import ChaplyginBlowup.SoundProfilePrimitiveLogBudget
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.ManuscriptFourierNorm

/-! Quantitative cost of the exact primitive list used by the first
completed packet. The constant is explicit before Mach is chosen. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem first_packet_primitive_budget (N : ℕ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    {G μ K ℓ R T P Hb rb Ab H r A L Hp rp Ap Peak Jprop : ℝ}
    (hG : 1 ≤ G) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hK : 1 ≤ K) (hKG : Real.log K ≤ G)
    (hℓ : 0 ≤ ℓ) (hℓ₁ : ℓ ≤ 1) (hR : 1 ≤ R)
    (hT : 0 ≤ T) (hTG : T ≤ Real.exp G) (hP : 1 ≤ P) (hPG : Real.log P ≤ G)
    (hHb : 1 ≤ Hb) (hrb : 1 ≤ rb) (hAb : 0 ≤ Ab) (hBg : Real.log Hb+Real.log rb+Ab ≤ G)
    (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hDer : Real.log H+Real.log r+A+Real.log L ≤ G)
    (hHp : 1 ≤ Hp) (hrp : 1 ≤ rp) (hAp : 0 ≤ Ap) (hPacket : Real.log Hp+Real.log rp+Ap ≤ G)
    (hPeak : 0 ≤ Peak) (hPeakG : Peak ≤ Real.exp G)
    (hJprop : 0 ≤ Jprop) (hJpropG : Jprop ≤ Real.exp G) :
    let θ := (2*(((N+1:ℕ):ℝ)+1))⁻¹
    let Aall := A+Ap+(Ab+θ*(1+Ab))
    let rall := r*rp*(2*rb)
    let Bc := 1+Sobolev.angularFourierFactor*Hb*((2*rb)^2*
      Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15))
    let H₀ := ‖soundFibreEquiv.toContinuousLinearMap‖*(μ*Hp)
    let H₂ := (Real.sqrt Angle.period*
      (((volume : Measure Space) (Metric.closedBall 0 (K*(ℓ/2))))^(1/2:ℝ)).toReal*
      (1+K*(ℓ/2)/R)^(5/4:ℝ))*H₀
    let ΞA := 1+Aall+Real.log P
    let primitives : List ℝ :=
      [T,6*K^3,H,1+H,L,rall,Peak,Bc,P,Jprop,2,H₀,H₂,H*profileTimeFactor L (N+1)]
    let Ξ := ΞA+Real.log (1+(primitives.map abs).sum)
    let fixed := 1+4*Sobolev.angularFourierFactor+
      4*Real.sqrt Angle.period*(1+Real.pi*4/3)*‖soundFibreEquiv.toContinuousLinearMap‖+
      ‖soundFibreEquiv.toContinuousLinearMap‖
    let shift := 2*C₁*3^16*(2*(((N+1:ℕ):ℝ)+1))^15
    let D := 8+shift+((N+1:ℕ):ℝ)+2*((N+1:ℕ):ℝ)^2+Real.log fixed
    1 ≤ 7+D+Real.log 15 ∧ ΞA ≤ 7*G ∧ Ξ ≤ (7+D+Real.log 15)*G := by
  intro θ Aall rall Bc H₀ H₂ ΞA primitives Ξ fixed shift D
  have fixedParts : 1 ≤ fixed ∧ 1+4*Sobolev.angularFourierFactor ≤ fixed ∧
      4*Real.sqrt Angle.period*(1+Real.pi*4/3)*‖soundFibreEquiv.toContinuousLinearMap‖ ≤ fixed ∧
      ‖soundFibreEquiv.toContinuousLinearMap‖ ≤ fixed := by
    have ha := Sobolev.angularFourierFactor_pos.le
    have hv : 0 ≤ 4*Real.sqrt Angle.period*(1+Real.pi*4/3)*‖soundFibreEquiv.toContinuousLinearMap‖ :=
      by positivity
    have hn := norm_nonneg soundFibreEquiv.toContinuousLinearMap
    dsimp only [fixed]
    constructor
    · linarith only [ha,hv,hn]
    constructor
    · linarith only [hv,hn]
    constructor <;> linarith only [ha,hv,hn]
  have logs : Real.log Hb ≤ G ∧ Real.log rb ≤ G ∧ Ab ≤ G ∧
      Real.log H ≤ G ∧ Real.log r ≤ G ∧ A ≤ G ∧ Real.log L ≤ G ∧
      Real.log Hp ≤ G ∧ Real.log rp ≤ G ∧ Ap ≤ G := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hBg,hDer,hPacket,hAb,hA,hAp,Real.log_nonneg hHb,Real.log_nonneg hrb,
        Real.log_nonneg hH,Real.log_nonneg hr,Real.log_nonneg hL,Real.log_nonneg hHp,Real.log_nonneg hrp]
  rcases logs with ⟨logHb,logrb,AbCap,logH,logr,ACap,logL,logHp,logrp,ApCap⟩
  have expCap {x : ℝ} (hx : 1 ≤ x) (hxG : Real.log x ≤ G) : x ≤ Real.exp G :=
    (Real.log_le_iff_le_exp (zero_lt_one.trans_le hx)).mp hxG
  have thetaBounds : 0 < θ ∧ θ ≤ 1 := by
    dsimp only [θ]
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (N+1)])⟩
  have AallBounds : 0 ≤ Aall ∧ Aall ≤ 5*G := by
    have hProduct := mul_le_of_le_one_left (by linarith only [hAb] : 0 ≤ 1+Ab) thetaBounds.2
    dsimp only [Aall]
    exact ⟨by positivity,by linarith only [ACap,ApCap,AbCap,hProduct,hG]⟩
  have XiABounds : 0 ≤ ΞA ∧ ΞA ≤ 7*G := by
    dsimp only [ΞA]
    exact ⟨by linarith only [AallBounds.1,Real.log_nonneg hP],
      by linarith only [AallBounds.2,hPG,hG]⟩
  have DBounds : 0 ≤ shift ∧ 0 ≤ Real.log fixed ∧ 8 ≤ D := by
    have hs : 0 ≤ shift := by dsimp only [shift]; positivity
    have hf := Real.log_nonneg fixedParts.1
    refine ⟨hs,hf,?_⟩
    dsimp only [D]
    linarith only [hs,hf,Nat.cast_nonneg (α := ℝ) (N+1),sq_nonneg ((N+1:ℕ):ℝ)]
  have expEnlarge {q : ℝ} (hq : q ≤ D) : Real.exp (q*G) ≤ Real.exp (D*G) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq (zero_le_one.trans hG))
  have fixedCap {c q : ℝ} (hc : c ≤ fixed) (hq : Real.log fixed+q ≤ D) :
      c*Real.exp (q*G) ≤ Real.exp (D*G) := by
    have hf : c ≤ Real.exp (Real.log fixed*G) := calc
      c ≤ fixed := hc
      _ = Real.exp (Real.log fixed) := (Real.exp_log (zero_lt_one.trans_le fixedParts.1)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right DBounds.2.1 hG)
    calc
      _ ≤ Real.exp (Real.log fixed*G)*Real.exp (q*G) := mul_le_mul_of_nonneg_right hf (Real.exp_nonneg _)
      _ = Real.exp ((Real.log fixed+q)*G) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := expEnlarge hq
  have powExp {x : ℝ} (hx : 0 ≤ x) (hxG : x ≤ Real.exp G) (n : ℕ) :
      x^n ≤ Real.exp ((n:ℝ)*G) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx hxG n
  have shiftBound : C₁*(1+Ab)*3^16*(θ⁻¹)^15 ≤ shift*G := by
    dsimp only [θ]
    rw [inv_inv]
    calc
      _ ≤ C₁*(2*G)*3^16*(2*(((N+1:ℕ):ℝ)+1))^15 := by
        gcongr
        linarith only [hG,AbCap]
      _ = _ := by dsimp only [shift]; ring
  have BcBound : Bc ≤ Real.exp (D*G) := by
    have productBound : Hb*rb^2*Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15) ≤ Real.exp ((3+shift)*G) := by
      calc
        _ ≤ (Real.exp G*Real.exp (2*G))*Real.exp (shift*G) :=
          mul_le_mul (mul_le_mul (expCap hHb logHb)
            (powExp (zero_le_one.trans hrb) (expCap hrb logrb) 2) (sq_nonneg _) (Real.exp_nonneg _))
            (Real.exp_le_exp.mpr shiftBound) (Real.exp_nonneg _) (by positivity)
        _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    have hOne : 1 ≤ Real.exp ((3+shift)*G) := Real.one_le_exp (by positivity)
    calc
      Bc = 1+(4*Sobolev.angularFourierFactor)*
          (Hb*rb^2*Real.exp (C₁*(1+Ab)*3^16*(θ⁻¹)^15)) := by dsimp only [Bc]; ring
      _ ≤ Real.exp ((3+shift)*G)+(4*Sobolev.angularFourierFactor)*Real.exp ((3+shift)*G) :=
        add_le_add hOne (mul_le_mul_of_nonneg_left productBound
          (mul_nonneg (by norm_num) Sobolev.angularFourierFactor_pos.le))
      _ = (1+4*Sobolev.angularFourierFactor)*Real.exp ((3+shift)*G) := by ring
      _ ≤ _ := fixedCap fixedParts.2.1 (by
        dsimp only [D]
        linarith only [Nat.cast_nonneg (α := ℝ) (N+1),sq_nonneg ((N+1:ℕ):ℝ)])
  have leadingCaps : 0 ≤ H₀ ∧ 0 ≤ H₂ ∧ H₀ ≤ Real.exp (D*G) ∧ H₂ ≤ Real.exp (D*G) := by
    have hμHp : μ*Hp ≤ Real.exp G :=
      (mul_le_of_le_one_left (zero_le_one.trans hHp) hμ₁).trans (expCap hHp logHp)
    have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
    refine ⟨hH₀,by dsimp only [H₂]; positivity,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left hμHp (norm_nonneg _)).trans
        (by simpa only [one_mul] using fixedCap (q := 1) fixedParts.2.2.2 (by
          dsimp only [D]
          linarith only [DBounds.1,Nat.cast_nonneg (α := ℝ) (N+1),sq_nonneg ((N+1:ℕ):ℝ)]))
    · calc
        H₂ ≤ ((4*Real.sqrt Angle.period*(1+Real.pi*4/3))*K^5)*H₀ :=
          mul_le_mul_of_nonneg_right (first_packet_cylinder_volume_cost hK hℓ hℓ₁ hR) hH₀
        _ = (4*Real.sqrt Angle.period*(1+Real.pi*4/3)*‖soundFibreEquiv.toContinuousLinearMap‖)*
            (K^5*(μ*Hp)) := by dsimp only [H₀]; ring
        _ ≤ (4*Real.sqrt Angle.period*(1+Real.pi*4/3)*‖soundFibreEquiv.toContinuousLinearMap‖)*
            (Real.exp (5*G)*Real.exp G) := mul_le_mul_of_nonneg_left
          (mul_le_mul (powExp (zero_le_one.trans hK) (expCap hK hKG) 5) hμHp
            (mul_nonneg hμ (zero_le_one.trans hHp)) (Real.exp_nonneg _)) (by positivity)
        _ = (4*Real.sqrt Angle.period*(1+Real.pi*4/3)*‖soundFibreEquiv.toContinuousLinearMap‖)*
            Real.exp (6*G) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ _ := fixedCap fixedParts.2.2.1 (by
          dsimp only [D]
          linarith only [DBounds.1,Nat.cast_nonneg (α := ℝ) (N+1),sq_nonneg ((N+1:ℕ):ℝ)])
  have timeCap : H*profileTimeFactor L (N+1) ≤ Real.exp (D*G) := by
    calc
      _ ≤ Real.exp G*Real.exp (((N+1:ℕ):ℝ)*G+2*((N+1:ℕ):ℝ)^2) :=
        mul_le_mul (expCap hH logH)
          (profileTimeFactor_le_exp_of_le_exp (zero_le_one.trans hL) (zero_le_one.trans hG)
            (expCap hL logL) (N+1))
          (profileTimeFactor_nonneg (zero_le_one.trans hL) _) (Real.exp_nonneg _)
      _ ≤ Real.exp ((1+((N+1:ℕ):ℝ)+2*((N+1:ℕ):ℝ)^2)*G) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [le_mul_of_one_le_right (by positivity : 0 ≤ 2*((N+1:ℕ):ℝ)^2) hG]
      _ ≤ _ := expEnlarge (by dsimp only [D]; linarith only [DBounds.1,DBounds.2.1])
  have twoExp : (2:ℝ) ≤ Real.exp G :=
    (by linarith only [hG] : 2 ≤ G+1).trans (Real.add_one_le_exp G)
  have radiusCap : rall ≤ Real.exp (D*G) := by
    calc
      rall = 2*(r*rp*rb) := by dsimp only [rall]; ring
      _ ≤ Real.exp G*(Real.exp G*Real.exp G*Real.exp G) := by
        gcongr
        · exact expCap hr logr
        · exact expCap hrp logrp
        · exact expCap hrb logrb
      _ = Real.exp (4*G) := by rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := expEnlarge ((by norm_num : (4:ℝ) ≤ 8).trans DBounds.2.2)
  have determinantCap : 6*K^3 ≤ Real.exp (D*G) := by
    have sixExp : (6:ℝ) ≤ Real.exp (5*G) :=
      (by linarith only [hG] : 6 ≤ 5*G+1).trans (Real.add_one_le_exp (5*G))
    calc
      _ ≤ Real.exp (5*G)*Real.exp (3*G) :=
        mul_le_mul sixExp (powExp (zero_le_one.trans hK) (expCap hK hKG) 3)
          (pow_nonneg (zero_le_one.trans hK) _) (Real.exp_nonneg _)
      _ = Real.exp (8*G) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := expEnlarge DBounds.2.2
  have plusCap : 1+H ≤ Real.exp (D*G) := by
    calc
      _ ≤ 2*Real.exp G := by linarith only [expCap hH logH,Real.one_le_exp (zero_le_one.trans hG)]
      _ ≤ Real.exp G*Real.exp G := mul_le_mul_of_nonneg_right twoExp (Real.exp_nonneg _)
      _ = Real.exp (2*G) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := expEnlarge ((by norm_num : (2:ℝ) ≤ 8).trans DBounds.2.2)
  have baseExp : Real.exp G ≤ Real.exp (D*G) := by
    simpa only [one_mul] using expEnlarge ((by norm_num : (1:ℝ) ≤ 8).trans DBounds.2.2)
  have primitiveBounds : ∀ x ∈ primitives, 0 ≤ x ∧ x ≤ Real.exp (D*G) := by
    simp only [primitives,List.forall_mem_cons]
    exact ⟨⟨hT,hTG.trans baseExp⟩,⟨by positivity,determinantCap⟩,
      ⟨zero_le_one.trans hH,(expCap hH logH).trans baseExp⟩,⟨by positivity,plusCap⟩,
      ⟨zero_le_one.trans hL,(expCap hL logL).trans baseExp⟩,
      ⟨by dsimp only [rall]; positivity,radiusCap⟩,⟨hPeak,hPeakG.trans baseExp⟩,
      ⟨by dsimp only [Bc]; positivity [Sobolev.angularFourierFactor_pos],BcBound⟩,
      ⟨zero_le_one.trans hP,(expCap hP hPG).trans baseExp⟩,⟨hJprop,hJpropG.trans baseExp⟩,
      ⟨by norm_num,twoExp.trans baseExp⟩,⟨leadingCaps.1,leadingCaps.2.2.1⟩,
      ⟨leadingCaps.2.1,leadingCaps.2.2.2⟩,
      ⟨mul_nonneg (zero_le_one.trans hH) (profileTimeFactor_nonneg (zero_le_one.trans hL) _),timeCap⟩,
      by simp⟩
  have XiCap : Ξ ≤ ΞA+D*G+Real.log 15 := by
    have h := (finiteProfilePrimitiveLogBudget XiABounds.1 primitives).2.2
      (mul_nonneg ((by norm_num : (0:ℝ) ≤ 8).trans DBounds.2.2) (zero_le_one.trans hG))
      (fun x hx => by rw [abs_of_nonneg (primitiveBounds x hx).1]; exact (primitiveBounds x hx).2)
    simpa only [show (primitives.length:ℝ) = 14 by norm_num [primitives],
      show (1:ℝ)+14 = 15 by norm_num] using h
  refine ⟨by linarith only [DBounds.2.2,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 15)],XiABounds.2,?_⟩
  nlinarith only [XiCap,XiABounds.2,
    le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 15)) hG]

end ChaplyginBlowup.Seed
