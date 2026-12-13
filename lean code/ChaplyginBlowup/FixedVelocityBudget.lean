import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Scalar bounds for the fixed-order velocities. All constants from
flow composition, the mass projection and the Hilbert trace are
absorbed in a single fixed power of the manuscript parameter P. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

private theorem sum_le_pow {P x y : ℝ} (hP : 2 ≤ P) {a b : ℕ}
    (hx : x ≤ P^a) (hy : y ≤ P^b) : x+y ≤ P^(max a b+1) := by
  have hp := one_le_two.trans hP
  calc
    x+y ≤ P^(max a b)+P^(max a b) := add_le_add
      (hx.trans (pow_le_pow_right₀ hp (le_max_left _ _)))
      (hy.trans (pow_le_pow_right₀ hp (le_max_right _ _)))
    _ = 2*P^(max a b) := (two_mul _).symm
    _ ≤ P*P^(max a b) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem product_le_pow {P x y : ℝ} (hP : 2 ≤ P) {a b : ℕ}
    (hx : x ≤ P^a) (hy : y ≤ P^b) (hy₀ : 0 ≤ y) : x*y ≤ P^(a+b) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy₀ (pow_nonneg (zero_le_two.trans hP) _)

private theorem iterated_le_pow {P x : ℝ} (hP : 2 ≤ P) {a b m : ℕ}
    (hx : x ≤ P^a) (hx₀ : 0 ≤ x) (hmb : m ≤ b) : x^m ≤ P^(a*b) := calc
  x^m ≤ (P^a)^m := pow_le_pow_left₀ hx₀ hx _
  _ = P^(a*m) := (pow_mul _ _ _).symm
  _ ≤ _ := pow_le_pow_right₀ (one_le_two.trans hP) (Nat.mul_le_mul_left _ hmb)

set_option maxHeartbeats 6500000 in
theorem exists_fixedVelocity_kinematic_cost (b a d₀ : ℕ) (C K Cr : ℝ)
    (hC : 0 < C) (hK : 0 < K) (hCr : 0 < Cr) :
    ∃ e : ℕ, ∀ {P Jx Jy Lx Ly Ns Nr : ℝ} {m : ℕ}, 2 ≤ P → m ≤ b →
    0 ≤ Jx → 0 ≤ Jy → 0 ≤ Ns → 0 ≤ Nr →
    Jx ≤ P^a → Jy ≤ P^a → Lx ≤ P^a → Ly ≤ P^a → Ns ≤ P^a → Nr ≤ P^a →
    let Fflow (J L : ℝ) := (2:ℝ)^m*(((m.factorial:ℝ)*(max 1 L)^m)*J^(1/2:ℝ)*((m+1:ℝ)*(3:ℝ)^m))*(3:ℝ)^(m+1)
    let Fmat (B : ℝ) := (2:ℝ)^m*(1+(2:ℝ)^m)*B
    let Csrc := (1+(2:ℝ)^m)*Fmat (1+C*(K*(1+(2:ℝ)^(b+2)*Ns)*Ns))*Fflow Jx Lx
    let Cread := Fflow Jy Ly*Fmat (1+Cr*Nr)
    0 ≤ Csrc ∧ 0 ≤ Cread ∧ Cread*(P^d₀*Csrc) ≤ P^e := by
  let M := max C (max K (max Cr (max ((3:ℝ)^(b+1)) (max ((b:ℝ)+1) (b.factorial:ℝ)))))
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  let f := b+q+a*b+a+1+q+q+q
  let s := b+1+b+(b+1)+(q+(q+(b+2+a+1)+a)+1)+f
  let r := f+(b+(b+1)+(q+a+1))
  refine ⟨r+d₀+s,?_⟩
  intro P Jx Jy Lx Ly Ns Nr m hp hmb hJx hJy hNs hNr hJxP hJyP hLxP hLyP hNsP hNrP Fflow Fmat Csrc Cread
  have hp₁ := one_le_two.trans hp
  have hM : M ≤ P^q := hq.le.trans (pow_le_pow_left₀ zero_le_two hp _)
  have hCP : C ≤ P^q := (le_max_left _ _).trans hM
  have hKP : K ≤ P^q := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hCrP : Cr ≤ P^q := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM
  have hThree : (3:ℝ)^(b+1) ≤ P^q :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hM
  have hDim : (m:ℝ)+1 ≤ P^q := (add_le_add (Nat.cast_le.mpr hmb) (le_rfl : (1:ℝ) ≤ 1)).trans
    (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hM)
  have hFac : (m.factorial:ℝ) ≤ P^q := (Nat.cast_le.mpr (Nat.factorial_le hmb)).trans
    (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hM)
  have hTwo : (2:ℝ)^m ≤ P^b := (pow_le_pow_left₀ zero_le_two hp _).trans (pow_le_pow_right₀ hp₁ hmb)
  have hOneTwo : 1+(2:ℝ)^m ≤ P^(b+1) := by
    simpa only [Nat.zero_max,pow_zero] using sum_le_pow hp (show (1:ℝ) ≤ P^0 by simp) hTwo
  have hOne {x : ℝ} {j : ℕ} (hx : x ≤ P^j) : 1+x ≤ P^(j+1) := by
    simpa only [Nat.zero_max] using sum_le_pow hp (show (1:ℝ) ≤ P^0 by simp) hx
  have flow_nonneg {J L : ℝ} (hJ : 0 ≤ J) : 0 ≤ Fflow J L := by dsimp only [Fflow]; positivity
  have flow_bound {J L : ℝ} (hJ : 0 ≤ J) (hJP : J ≤ P^a) (hLP : L ≤ P^a) : Fflow J L ≤ P^f := by
    have hJr : 0 ≤ J^(1/2:ℝ) := Real.rpow_nonneg hJ _
    have hJ₁ : J^(1/2:ℝ) ≤ P^(a+1) := by
      rw [← Real.sqrt_eq_rpow]
      calc
        _ ≤ 1+J := (Real.sqrt_le_sqrt (le_add_of_nonneg_left (zero_le_one : 0 ≤ (1:ℝ)))).trans
          (Real.sqrt_le_self_iff.mpr (Or.inr (le_add_of_nonneg_right hJ)))
        _ ≤ _ := hOne hJP
    have hLm := iterated_le_pow hp (max_le (one_le_pow₀ hp₁) hLP) (zero_le_one.trans (le_max_left _ _)) hmb
    have hTh : (3:ℝ)^m ≤ P^q := (pow_le_pow_right₀ (by norm_num) (by omega : m ≤ b+1)).trans hThree
    have hTh' : (3:ℝ)^(m+1) ≤ P^q := (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hmb 1)).trans hThree
    have hp₀ := product_le_pow hp hFac hLm (by positivity)
    have hp₁' := product_le_pow hp hp₀ hJ₁ hJr
    have hInner := product_le_pow hp hp₁'
      (product_le_pow hp hDim hTh (by positivity)) (by positivity)
    have h := product_le_pow hp (product_le_pow hp hTwo hInner (by positivity)) hTh' (by positivity)
    exact h.trans (pow_le_pow_right₀ hp₁ (by dsimp only [f]; omega))
  have hFmat {B : ℝ} {i : ℕ} (hB : 0 ≤ B) (hBP : B ≤ P^i) : Fmat B ≤ P^(b+(b+1)+i) :=
    product_le_pow hp (product_le_pow hp hTwo hOneTwo (by positivity)) hBP hB
  have hTwob : (2:ℝ)^(b+2) ≤ P^(b+2) := pow_le_pow_left₀ zero_le_two hp _
  have hSp := hOne (product_le_pow hp hCP
    (product_le_pow hp (product_le_pow hp hKP (hOne (product_le_pow hp hTwob hNsP hNs)) (by positivity))
      hNsP hNs) (by positivity))
  have hRp := hOne (product_le_pow hp hCrP hNrP hNr)
  have hSrc : Csrc ≤ P^s := by
    have h := product_le_pow hp
      (product_le_pow hp hOneTwo (hFmat (by positivity) hSp) (by dsimp only [Fmat]; positivity))
      (flow_bound hJx hJxP hLxP) (flow_nonneg hJx)
    exact h.trans (pow_le_pow_right₀ hp₁ (by dsimp only [s]; omega))
  have hRead : Cread ≤ P^r := product_le_pow hp (flow_bound hJy hJyP hLyP)
    (hFmat (by positivity) hRp) (by dsimp only [Fmat]; positivity)
  have hCsrc : 0 ≤ Csrc := by dsimp only [Csrc,Fflow,Fmat]; positivity
  have hCread : 0 ≤ Cread := by dsimp only [Cread,Fflow,Fmat]; positivity
  refine ⟨hCsrc,hCread,(product_le_pow hp hRead (product_le_pow hp le_rfl hSrc hCsrc) (by positivity)).trans ?_⟩
  exact pow_le_pow_right₀ hp₁ (by omega)

set_option maxHeartbeats 8000000 in
theorem exists_fixedVelocity_trace_cost (b a : ℕ) :
    ∃ e : ℕ, ∀ {P T B Bv Bγ Bmat W D H Src ell : ℝ} {m : ℕ},
    2 ≤ P → 0 < T → m ≤ b →
    0 ≤ B → 0 ≤ Bv → 0 ≤ Bγ → 0 ≤ Bmat → 0 ≤ W → 0 ≤ D → 0 ≤ H → 0 ≤ Src →
    B ≤ P^a → Bv ≤ P^a → Bγ ≤ P^a → Bmat ≤ P^a →
    Real.sqrt T ≤ P^a → (Real.sqrt T)⁻¹ ≤ P^a → T/Real.pi ≤ P^a →
    0 ≤ ell → ell*(T/Real.pi) ≤ 1 →
    W ≤ Src → D ≤ P^a*Src → H ≤ P^a*Src →
    let Fmat (B : ℝ) := (2:ℝ)^m*(1+(2:ℝ)^m)*B
    let C := (1+(2:ℝ)^m*B/P⁻¹)^m*((P⁻¹+P)/P⁻¹)
    let E := 2*max ((2:ℝ)^m) (max ((2:ℝ)^m*(1+C)*(3:ℝ)^(m+1)) (Fmat Bmat))
    let L := D+H
    let Lz := Real.sqrt P*(E^2*L)
    let LD := Real.sqrt P*(E^8*L)
    let Z := (2:ℝ)^m*(Real.sqrt P⁻¹)⁻¹*
      (Lz/Real.sqrt T+Real.sqrt T*(LD+(3*(2:ℝ)^m*Bv+Bγ)*Lz))
    (2:ℝ)^m*(Z+(2:ℝ)^m*C*W)+(2:ℝ)^m*(D+Fmat Bmat*((T/Real.pi)*D))+ell*((T/Real.pi)*D) ≤ P^e*Src := by
  let c := (b+a+2)*b+3
  let mat := b+b+1+a
  let ec := 1+max b (max (b+(c+1)+2*(b+1)) mat)
  let z := 1+(ec*2+(a+1))
  let d := 1+(ec*8+(a+1))
  let tr := (b+1)+(max ((a:ℕ)+z) (a+(max d (b+a+3+z)+1))+1)
  let v := b+(max tr (b+c)+1)
  let r := b+(max a (mat+(a+a))+1)
  refine ⟨max (max v r+1) a+1,?_⟩
  intro P T B Bv Bγ Bmat W D H Src ell m hP hT hmb hB hBv hBγ hBmat hW hD hH hSrc
    hBP hBvP hBγP hBmatP hTp hTip hTπ hell hellT hWS hDS hHS Fmat C E L Lz LD Z
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_lt_two.trans_le hP
  have hOne {x : ℝ} {j : ℕ} (hx : x ≤ P^j) : 1+x ≤ P^(j+1) := by
    simpa only [Nat.zero_max] using sum_le_pow hP (show (1:ℝ) ≤ P^0 by simp) hx
  have hProd {u B : ℝ} {i j : ℕ} (hu : u ≤ P^i) (hB : B ≤ P^j*Src) (hB₀ : 0 ≤ B) :
      u*B ≤ P^(i+j)*Src := by
    rw [pow_add,mul_assoc]
    exact mul_le_mul hu hB hB₀ (by positivity)
  have hSum {u w : ℝ} {i j : ℕ} (hu : u ≤ P^i*Src) (hw : w ≤ P^j*Src) :
      u+w ≤ P^(max i j+1)*Src := by
    refine (add_le_add hu hw).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (sum_le_pow hP (show P^i ≤ P^i from le_rfl) (show P^j ≤ P^j from le_rfl)) hSrc
  have hTwo : (2:ℝ)^m ≤ P^b := (pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁ hmb)
  have hThree : (3:ℝ)^(m+1) ≤ P^(2*(b+1)) := by
    have h3 : (3:ℝ) ≤ P^2 := (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP _)
    exact iterated_le_pow hP h3 (by norm_num) (Nat.add_le_add_right hmb 1)
  have hMat : Fmat Bmat ≤ P^mat := by
    change (2:ℝ)^m*(1+(2:ℝ)^m)*Bmat ≤ _
    have h := product_le_pow hP (product_le_pow hP hTwo (hOne hTwo) (by positivity)) hBmatP hBmat
    exact h.trans (pow_le_pow_right₀ hP₁ (by dsimp only [mat]; omega))
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  have hCP : C ≤ P^c := by
    change (1+(2:ℝ)^m*B/P⁻¹)^m*((P⁻¹+P)/P⁻¹) ≤ _
    rw [div_inv_eq_mul,div_inv_eq_mul,add_mul,inv_mul_cancel₀ hP₀.ne',← pow_two]
    have hB' := product_le_pow hP (product_le_pow hP hTwo hBP hB) (show P ≤ P^1 by simp) hP₀.le
    have h := product_le_pow hP (iterated_le_pow hP (hOne hB') (by positivity) hmb)
      (hOne (show P^2 ≤ P^2 from le_rfl)) (by positivity)
    exact h.trans (pow_le_pow_right₀ hP₁ (by dsimp only [c]; rfl))
  have hE₀ : 0 ≤ E := mul_nonneg (by norm_num) ((by positivity : 0 ≤ (2:ℝ)^m).trans (le_max_left _ _))
  have hEP : E ≤ P^ec := by
    apply product_le_pow hP (show (2:ℝ) ≤ P^1 by simpa using hP) _ ((by positivity : 0 ≤ (2:ℝ)^m).trans (le_max_left _ _))
    apply max_le (hTwo.trans (pow_le_pow_right₀ hP₁ (le_max_left _ _)))
    apply max_le
    · have h := product_le_pow hP (product_le_pow hP hTwo (hOne hCP) (by positivity)) hThree (by positivity)
      exact h.trans (pow_le_pow_right₀ hP₁ ((le_max_left _ _).trans (le_max_right _ _)))
    · exact hMat.trans (pow_le_pow_right₀ hP₁ ((le_max_right _ _).trans (le_max_right _ _)))
  have hL₀ : 0 ≤ L := add_nonneg hD hH
  have hL : L ≤ P^(a+1)*Src := by simpa only [max_self] using hSum hDS hHS
  have hSqP : Real.sqrt P ≤ P^1 := by simpa only [pow_one] using Real.sqrt_le_self_iff.mpr (Or.inr hP₁)
  have hz₀ : 0 ≤ Lz := by dsimp only [Lz]; positivity
  have hd₀ : 0 ≤ LD := by dsimp only [LD]; positivity
  have hE2 : E^2 ≤ P^(ec*2) := iterated_le_pow hP hEP hE₀ le_rfl
  have hE8 : E^8 ≤ P^(ec*8) := iterated_le_pow hP hEP hE₀ le_rfl
  have hzP : Lz ≤ P^z*Src := hProd hSqP (hProd hE2 hL hL₀) (by positivity)
  have hdP : LD ≤ P^d*Src := hProd hSqP (hProd hE8 hL hL₀) (by positivity)
  have hCoef : 3*(2:ℝ)^m*Bv+Bγ ≤ P^(b+a+3) := by
    have h3 := (by norm_num : (3:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ zero_le_two hP 2)
    have h := sum_le_pow hP (product_le_pow hP (product_le_pow hP h3 hTwo (by positivity)) hBvP hBv) hBγP
    exact h.trans (pow_le_pow_right₀ hP₁ (by omega))
  have hQi : (Real.sqrt P⁻¹)⁻¹ ≤ P^1 := by rw [Real.sqrt_inv,inv_inv]; exact hSqP
  have hInv : Lz/Real.sqrt T ≤ P^(a+z)*Src := by
    rw [div_eq_mul_inv,mul_comm]
    exact hProd hTip hzP hz₀
  have hRight : LD+(3*(2:ℝ)^m*Bv+Bγ)*Lz ≤ P^(max d (b+a+3+z)+1)*Src :=
    hSum hdP (hProd hCoef hzP hz₀)
  have hZ : Z ≤ P^tr*Src := hProd (product_le_pow hP hTwo hQi (by positivity))
    (hSum hInv (hProd hTp hRight (by positivity))) (by positivity)
  have hV : (2:ℝ)^m*(Z+(2:ℝ)^m*C*W) ≤ P^v*Src := by
    have h := hProd (product_le_pow hP hTwo hCP hC₀) (show W ≤ P^0*Src by simpa using hWS) hW
    exact hProd hTwo (hSum hZ h) (by positivity)
  have hR : (2:ℝ)^m*(D+Fmat Bmat*((T/Real.pi)*D)) ≤ P^r*Src :=
    hProd hTwo (hSum hDS (hProd hMat (hProd hTπ hDS hD) (by positivity))) (by positivity)
  have hDisp : ell*((T/Real.pi)*D) ≤ P^a*Src := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left hD hellT).trans hDS
  exact hSum (hSum hV hR) hDisp

end ChaplyginBlowup.Acoustic
