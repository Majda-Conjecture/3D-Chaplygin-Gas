import ChaplyginBlowup.SoundProfileTransverseSourceBudget
import ChaplyginBlowup.SoundProfileTransverseForceTimeCost
import ChaplyginBlowup.SoundProfileTransverseForcingShiftBudget
import ChaplyginBlowup.SoundProfilePullbackExponentialCost

/-! The exact projected transverse forcing after its history-compatible
time recurrence and pullback on the original physical weight. -/

noncomputable section

open Finset
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

/-- Weighted size, unweighted size and the derivative radius of the
transverse driving term. -/
def closedTransverseForcingArrayBudget (Cs Cv Cforce a r θ ρpos Dpos Δinv Jinv w R Peak : ℝ)
    (p n : ℕ) (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ) : ℝ × ℝ × ℝ :=
  let q := p-1
  let r₂ := 2*r
  let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
  let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
  let CV (i j : ℕ) := Hm i j+Peak*Hu i j
  let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
  let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
  let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
  let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
     18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
  let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
  let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
  let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
    (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
  let out (C : ℕ → ℝ) := ∑ k ∈ range (q+1),
    C k*r₂^(k+1)*Real.exp (Cs*(1+a)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)
  let Ctransport := ∑ j ∈ range (q+1), Hv j*r₂^j*Real.exp (Cv*(1+a)*(1+(j:ℝ))^16*(θ⁻¹)^15)
  let A₀ := a+θ*(1+a)
  let AforceAt : ℕ → ℝ := Nat.rec A₀ (fun _ a => a+θ*(1+a))
  let rForceAt : ℕ → ℝ := Nat.rec r₂ (fun _ s => 8*s)
  let forceCost (j : ℕ) := 4*rForceAt j*Real.exp (Cforce*(1+AforceAt j)*2^16*(θ⁻¹)^15)
  let HforceAt : ℕ → ℝ := Nat.rec (out Sskew+out Sp+2*out So)
    (fun j h => h*(1+(2:ℝ)^q*(3*Ctransport*forceCost j)))
  let rf := ∑ j ∈ range (q+1), 2*(ρpos*((Dpos+1)*(4*rForceAt j)+2)*Real.exp (AforceAt j))
  let H₂ := ((1+Δinv/R)^(2*w)*Jinv)^(1/(2:ℝ≥0∞)).toReal * ∑ j ∈ range (q+1), HforceAt j
  let H₀ := ∑ j ∈ range (q+1), HforceAt j
  (H₂,H₀,rf)

set_option maxHeartbeats 19000000 in
theorem closedTransverseForcingArrayBudget_le_exp
    {Cs Cv Cforce w R a r ρpos Dpos Δinv Jinv Peak U UA : ℝ}
    (N p n : ℕ) (hp : p ≤ N) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hU : 1 ≤ U) (ha : 0 ≤ a) (haU : 1+a ≤ UA) (hAU : UA ≤ U)
    (hCs : 0 ≤ Cs) (hCv : 0 ≤ Cv) (hCf : 0 ≤ Cforce)
    (hw : 0 ≤ w) (hw' : w ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hΔi : 0 ≤ Δinv) (hΔiU : Δinv ≤ Real.exp U) (hJi : 0 ≤ Jinv) (hJiU : Jinv ≤ Real.exp U)
    (hr : 1 ≤ r) (hrU : r ≤ Real.exp U)
    (hρ : 0 ≤ ρpos) (hρU : ρpos ≤ Real.exp U) (hD : 0 ≤ Dpos) (hDU : Dpos ≤ Real.exp U)
    (hP : 0 ≤ Peak) (hPU : Peak ≤ Real.exp U)
    (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ)
    (hCo₀ : ∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j)
    (hCo : ∀ j ≤ p-1, Hv j ≤ Real.exp U ∧ Hb j ≤ Real.exp U ∧ Hc j ≤ Real.exp U ∧ Hi j ≤ Real.exp U)
    (hSlot₀ : ∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j)
    (hSlot : ∀ i ∈ Icc 1 n, ∀ j ≤ p-1, Hm i j ≤ Real.exp U ∧ Hu i j ≤ Real.exp U) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    let U₀ := 4*U
    let Uforce := (320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32)*Q^32*U₀
    let U₁ := (60+Cforce*(2:ℝ)^31)*Q^16*Uforce
    let f := closedTransverseForcingArrayBudget Cs Cv Cforce a r θ ρpos Dpos Δinv Jinv w R Peak p n Hv Hb Hc Hi Hm Hu
    0 ≤ U₁ ∧ 0 ≤ f.1 ∧ f.1 ≤ Real.exp (4*U+U₁) ∧ 0 ≤ f.2.1 ∧ f.2.1 ≤ Real.exp U₁ ∧
      0 ≤ f.2.2 ∧ f.2.2 ≤ Real.exp U₁ := by
  intro Q θ U₀ Uforce U₁ f
  let q := p-1
  let r₂ := 2*r
  let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
  let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
  let CV (i j : ℕ) := Hm i j+Peak*Hu i j
  let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
  let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
  let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
  let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
     18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
  let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
  let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
  let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
    (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
  let out (C : ℕ → ℝ) := ∑ k ∈ range (q+1),
    C k*r₂^(k+1)*Real.exp (Cs*(1+a)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)
  let Ctransport := ∑ j ∈ range (q+1), Hv j*r₂^j*Real.exp (Cv*(1+a)*(1+(j:ℝ))^16*(θ⁻¹)^15)
  let A₀ := a+θ*(1+a)
  let AforceAt : ℕ → ℝ := Nat.rec A₀ (fun _ a => a+θ*(1+a))
  let rForceAt : ℕ → ℝ := Nat.rec r₂ (fun _ s => 8*s)
  let forceCost (j : ℕ) := 4*rForceAt j*Real.exp (Cforce*(1+AforceAt j)*2^16*(θ⁻¹)^15)
  let HforceAt : ℕ → ℝ := Nat.rec (out Sskew+out Sp+2*out So)
    (fun j h => h*(1+(2:ℝ)^q*(3*Ctransport*forceCost j)))
  let rf := ∑ j ∈ range (q+1), 2*(ρpos*((Dpos+1)*(4*rForceAt j)+2)*Real.exp (AforceAt j))
  let H₂ := ((1+Δinv/R)^(2*w)*Jinv)^(1/(2:ℝ≥0∞)).toReal * ∑ j ∈ range (q+1), HforceAt j
  let H₀ := ∑ j ∈ range (q+1), HforceAt j
  change 0 ≤ U₁ ∧ 0 ≤ H₂ ∧ H₂ ≤ Real.exp (4*U+U₁) ∧ 0 ≤ H₀ ∧ H₀ ≤ Real.exp U₁ ∧
    0 ≤ rf ∧ rf ≤ Real.exp U₁
  have hUpos := zero_le_one.trans hU
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQpos := zero_le_one.trans hQ
  have hnQ : (n:ℝ) ≤ Q := (show (n:ℝ) ≤ (N:ℝ) by exact_mod_cast hnN).trans (le_add_of_nonneg_right zero_le_one)
  have hqN : q ≤ N := (Nat.sub_le _ _).trans hp
  have hqQ : (q:ℝ)+1 ≤ Q := (add_le_add (by exact_mod_cast hqN) (le_refl (1:ℝ)))
  have haz : a ≤ U := by linarith only [haU,hAU]
  have hrz := zero_le_one.trans hr
  have h4U : U ≤ U₀ := by dsimp only [U₀]; linarith only [hUpos]
  have hExp := Real.exp_le_exp.mpr h4U
  have hlog (b : ℝ) (hb : 0 ≤ b) : b ≤ Real.exp (b*U) :=
    (le_mul_of_one_le_right hb hU).trans (by linarith only [Real.add_one_le_exp (b*U)])
  have hmul {x y a b : ℝ} (hy : 0 ≤ y) (hx : x ≤ Real.exp a) (hy' : y ≤ Real.exp b) : x*y ≤ Real.exp (a+b) := by
    rw [Real.exp_add]
    exact mul_le_mul hx hy' hy (Real.exp_nonneg _)
  have hadd {x y a : ℝ} (hx : x ≤ Real.exp a) (hy : y ≤ Real.exp a) : x+y ≤ Real.exp (a+U) := by
    rw [Real.exp_add]
    exact ((add_le_add hx hy).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)) (Real.exp_nonneg _))
  have hCV₀ (i j : ℕ) : 0 ≤ CV i j := add_nonneg (hSlot₀ i j).1 (mul_nonneg hP (hSlot₀ i j).2)
  have hCV (i : ℕ) (hi : i ∈ Icc 1 n) (j : ℕ) (hj : j ≤ q) : CV i j ≤ Real.exp U₀ := by
    have hO := hmul (hSlot₀ i j).2 hPU (hSlot i hi j hj).2
    have hM := (hSlot i hi j hj).1.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hUpos))
    exact (hadd hM hO).trans (Real.exp_le_exp.mpr (by dsimp only [U₀]; linarith only [hUpos]))
  have hSQ (k : ℕ) (hk : k ≤ q) := transverseProjectedSourceCosts_le_exp (n := n) (q := q)
    (U := U₀) (hU.trans h4U) (Hv := Hv) (Hb := Hb) (Hc := Hc) (Hi := Hi)
      (CV := CV) (Hm := Hm) (Hu := Hu) hn (fun j hj => ⟨⟨(hCo₀ j).1,(hCo j hj).1.trans hExp⟩,
        ⟨(hCo₀ j).2.1,(hCo j hj).2.1.trans hExp⟩,⟨(hCo₀ j).2.2.1,(hCo j hj).2.2.1.trans hExp⟩,
        ⟨(hCo₀ j).2.2.2,(hCo j hj).2.2.2.trans hExp⟩⟩)
      (fun i hi j hj => ⟨⟨hCV₀ i j,hCV i hi j hj⟩,⟨(hSlot₀ i j).1,(hSlot i hi j hj).1.trans hExp⟩,
        ⟨(hSlot₀ i j).2,(hSlot i hi j hj).2.trans hExp⟩⟩) k hk
  let B := (260+5*Q)*U₀
  have hU₀ : 0 ≤ U₀ := hUpos.trans h4U
  have hB : U₀ ≤ B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 260+5*Q by linarith only [hQ]) hU₀
  have hRoom (k : ℕ) (hk : k ≤ q) : Sskew k ≤ Real.exp B ∧ Sp k ≤ Real.exp B ∧ So k ≤ Real.exp B := by
    obtain ⟨hS,hSp,hSo⟩ := hSQ k hk
    exact ⟨hS.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hQ,hqQ]) hU₀)),
      hSp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hQ,hqQ]) hU₀)),
      hSo.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hnQ,hqQ]) hU₀))⟩
  have hr₂ : 0 < r₂ := mul_pos zero_lt_two (zero_lt_one.trans_le hr)
  have hr₂U : r₂ ≤ Real.exp U₀ :=
    (hmul hrz (hlog 2 zero_le_two) hrU).trans (Real.exp_le_exp.mpr (by dsimp only [U₀]; linarith only [hUpos]))
  let F := out Sskew+out Sp+2*out So
  obtain ⟨hFcost,hCtv₀,hCtv⟩ := transverseForcingShiftCosts_le_exp N q hqN (hU.trans h4U) hCs hCv
    (haz.trans h4U) hrz hr₂U hB hRoom (fun j hj => ⟨(hCo₀ j).1,(hCo j hj).1.trans hExp⟩)
  have hQp : Q ≤ Q^31 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (by decide : 1 ≤ 31)
  have hQ31 := hQ.trans hQp
  have hQ32 : Q^31 ≤ Q^32 := pow_le_pow_right₀ hQ (by decide)
  have hForce (b : ℝ) (hb : 0 ≤ b) (hPay : b ≤ 320+Cs*(2:ℝ)^32+Cv*(2:ℝ)^32) :
      b*Q^31*U₀ ≤ Uforce := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul hPay hQ32 (pow_nonneg hQpos _) (hb.trans hPay)) hU₀
  have hBpoly : B ≤ 265*Q^31*U₀ := by
    apply mul_le_mul_of_nonneg_right _ hU₀
    nlinarith only [hQp,hQ31]
  have hFtop : F ≤ Real.exp Uforce := by
    apply hFcost.trans
    apply Real.exp_le_exp.mpr
    have hFactor : (269+Cs*(2:ℝ)^32)*Q^31*U₀ ≤ Uforce :=
      hForce _ (by positivity) (by linarith only [mul_nonneg hCv (by positivity : 0 ≤ (2:ℝ)^32)])
    calc
      _ ≤ 265*Q^31*U₀+(4+Cs*(2:ℝ)^32)*Q^31*U₀ := add_le_add hBpoly le_rfl
      _ = (269+Cs*(2:ℝ)^32)*Q^31*U₀ := by ring
      _ ≤ _ := hFactor
  have hCtvTop : Ctransport ≤ Real.exp Uforce := hCtv.trans (Real.exp_le_exp.mpr
    (hForce _ (by positivity) (by linarith only [mul_nonneg hCs (by positivity : 0 ≤ (2:ℝ)^32)])))
  have hLift : U₀ ≤ Uforce := by
    have hs₀ : 0 ≤ Cs*(2:ℝ)^32 := by positivity
    have hv₀ : 0 ≤ Cv*(2:ℝ)^32 := by positivity
    have h := hForce 1 zero_le_one (by linarith only [hs₀,hv₀])
    exact (le_mul_of_one_le_left hU₀ hQ31).trans (by simpa only [one_mul] using h)
  have hUforce := hU.trans (h4U.trans hLift)
  have hAforce : (1+a)*Real.exp 1 ≤ U₀ := by
    have hThree : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h' : (1+a)*Real.exp 1 ≤ U*3 := by
      exact mul_le_mul (haU.trans hAU) hThree (Real.exp_nonneg _) hUpos
    exact h'.trans (by dsimp only [U₀]; linarith only [hUpos])
  have hExp₂ := Real.exp_le_exp.mpr (h4U.trans hLift)
  obtain ⟨_,hH₀,hrf⟩ := closedTransverseForceTimeCosts_le_exp N q hqN hUforce ha
    (UA := U₀) hAforce hLift hr₂ (hr₂U.trans (Real.exp_le_exp.mpr hLift)) hCf hCtv₀ hCtvTop hFtop
      hρ (hρU.trans hExp₂) hD (hDU.trans hExp₂)
  have hScope : Uforce ≤ U₁ := by
    dsimp only [U₁]
    have hPoly : 1 ≤ (60+Cforce*(2:ℝ)^31)*Q^16 := one_le_mul_of_one_le_of_one_le
      (by linarith only [mul_nonneg hCf (by positivity : 0 ≤ (2:ℝ)^31)]) (one_le_pow₀ hQ)
    exact le_mul_of_one_le_left (zero_le_one.trans hUforce) hPoly
  have hH₀' : H₀ ≤ Real.exp U₁ := by
    apply hH₀.trans
    apply Real.exp_le_exp.mpr
    have hCoeff : 27+Cforce*(2:ℝ)^31 ≤ 60+Cforce*(2:ℝ)^31 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (pow_nonneg hQpos 16)) (zero_le_one.trans hUforce)
  have hrf' : rf ≤ Real.exp U₁ := by
    apply hrf.trans
    apply Real.exp_le_exp.mpr
    have hQ16 : Q ≤ Q^16 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (by decide : 1 ≤ 16)
    have hPoly : (24:ℝ) ≤ 60+Cforce*(2:ℝ)^31 := by linarith only [mul_nonneg hCf (by positivity : 0 ≤ (2:ℝ)^31)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hPoly hQ16 hQpos (by positivity)) (zero_le_one.trans hUforce)
  have hUk : 0 ≤ U₁ := (zero_le_one.trans hUforce).trans hScope
  have hDb (k : ℕ) : 0 ≤ Hd k := sum_nonneg (fun j _ => by
    exact mul_nonneg (by norm_num) (mul_nonneg (hCo₀ j).2.2.2 (hCo₀ (k-j)).2.1))
  have hEb (k : ℕ) : 0 ≤ He k := sum_nonneg (fun j _ => by
    exact mul_nonneg (mul_nonneg (by norm_num) (hDb j)) (hSlot₀ n (k-j)).2)
  have hKb (k : ℕ) : 0 ≤ Ks k := sum_nonneg (fun j _ => by
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg zero_le_two (hCo₀ j).1) (hCo₀ (k-j)).2.1))
  have hSskew₀ (k : ℕ) : 0 ≤ Sskew k := sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (by norm_num) (hKb j)) (hEb (k-j)))
  have hSp₀ (k : ℕ) : 0 ≤ Sp k := sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (by norm_num) (hCo₀ j).2.2.1) (hSlot₀ n (k-j)).2)
  have hSlow (k : ℕ) (ij : ℕ × ℕ) : 0 ≤ slow k ij := add_nonneg
    (mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (hCV₀ ij.2 j) (hSlot₀ ij.1 (k-j)).2))
    (mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (hSlot₀ ij.1 j).1 (hSlot₀ ij.2 (k-j)).2))
  have hPhase (c : ℝ) (hc : 0 ≤ c) (i j : ℕ) : 0 ≤ phase c i j := sum_nonneg (fun l _ =>
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hc (hCo₀ l).2.1)) (hCV₀ i (j-l)))
  have hAng (c : ℝ) (hc : 0 ≤ c) (i l k : ℕ) : 0 ≤ angular k c i l := sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (by norm_num) (hPhase c hc i j)) (hSlot₀ l (k-j)).2)
  have hSo₀ (k : ℕ) : 0 ≤ So k := add_nonneg
    (add_nonneg (sum_nonneg fun ij _ => hSlow k ij) (sum_nonneg fun ij _ => hAng 2 zero_le_two ij.1 ij.2 k))
    (hAng 1 zero_le_one n 1 k)
  have hOut (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) : 0 ≤ out F := sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (hF j) (pow_nonneg hr₂.le _)) (Real.exp_nonneg _))
  have hF₀ : 0 ≤ F := add_nonneg (add_nonneg (hOut _ hSskew₀) (hOut _ hSp₀)) (mul_nonneg zero_le_two (hOut _ hSo₀))
  have hrAt (j : ℕ) : 0 < rForceAt j := by
    induction j with
    | zero => exact hr₂
    | succ j ih => exact mul_pos (by norm_num) ih
  have hHforce (j : ℕ) : 0 ≤ HforceAt j := by
    induction j with
    | zero => exact hF₀
    | succ j ih =>
      change 0 ≤ HforceAt j*(1+(2:ℝ)^q*(3*Ctransport*forceCost j))
      have hfc : 0 ≤ forceCost j := by dsimp only [forceCost]; positivity [hrAt j]
      positivity
  have hH₀z : 0 ≤ H₀ := sum_nonneg (fun j _ => hHforce j)
  have hPB : 0 ≤ 1+Δinv/R := add_nonneg zero_le_one (div_nonneg hΔi (zero_le_one.trans hR))
  have hH₂z : 0 ≤ H₂ := by
    dsimp only [H₂]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hPB _) hJi) _) hH₀z
  have hH₂' : H₂ ≤ Real.exp (4*U+U₁) :=
    hmul hH₀z (profilePullbackWeightDistortion_le_exp hU hR hΔi hΔiU hJi hJiU hw hw') hH₀'
  have hrfz : 0 ≤ rf := sum_nonneg (fun j _ => mul_nonneg zero_le_two
    (mul_nonneg (mul_nonneg hρ (add_nonneg (mul_nonneg (by positivity) (by positivity [hrAt j])) zero_le_two))
      (Real.exp_nonneg _)))
  exact ⟨hUk,hH₂z,hH₂',hH₀z,hH₀',hrfz,hrf'⟩

end ChaplyginBlowup.Acoustic
