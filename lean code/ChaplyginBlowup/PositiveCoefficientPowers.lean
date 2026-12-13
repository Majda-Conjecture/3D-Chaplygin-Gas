import ChaplyginBlowup.NonlinearCoefficientComposition
import ChaplyginBlowup.OrderedFinpartitionCount
import ChaplyginBlowup.CoordinateJetNorm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Sound speed, density, and pulled-back mass are positive scalar
coefficients. The scalar real-power derivatives follow the formula in
OpenAI's NavierStokes/WeightedQuotients.lean at
f9e8bc5b38b6e212696e8a30e3e91517af887bbd. The spatial estimates use the
nonconstant coefficient in actual weighted L². -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Sobolev

private def realPowerCoefficient (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => realPowerCoefficient p n*(p-(n:ℝ))

private theorem iteratedDeriv_realPower {p x : ℝ} (hx : 0 < x) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => t^p) x = realPowerCoefficient p n*x^(p-(n:ℝ)) := by
  induction n generalizing x with
  | zero => simp [realPowerCoefficient]
  | succ n ih =>
    have hEq : iteratedDeriv n (fun t : ℝ => t^p) =ᶠ[𝓝 x]
        (fun t => realPowerCoefficient p n*t^(p-(n:ℝ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    have hD := (Real.hasDerivAt_rpow_const (p := p-(n:ℝ)) (Or.inl hx.ne')).const_mul
      (realPowerCoefficient p n)
    rw [iteratedDeriv_succ,(hD.congr_of_eventuallyEq hEq).deriv]
    simp only [realPowerCoefficient,Nat.cast_succ]
    rw [show p-(n:ℝ)-1 = p-((n:ℝ)+1) by ring]
    ring

private theorem abs_realPowerCoefficient_le {p : ℝ} (hp : |p| ≤ 3) (n : ℕ) :
    |realPowerCoefficient p n| ≤ (3:ℝ)^n*(n.factorial:ℝ) := by
  induction n with
  | zero => simp [realPowerCoefficient]
  | succ n ih =>
    have hFactor : |p-(n:ℝ)| ≤ 3*((n:ℝ)+1) := by
      calc
        _ ≤ |p|+|(n:ℝ)| := by
          simpa only [sub_eq_add_neg,abs_neg] using abs_add_le p (-(n:ℝ))
        _ ≤ 3+(n:ℝ) := by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
          (add_le_add hp (show (n:ℝ) ≤ n from le_rfl))
        _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ = |realPowerCoefficient p n| *|p-(n:ℝ)| := by rw [realPowerCoefficient,abs_mul]
      _ ≤ ((3:ℝ)^n*(n.factorial:ℝ))*(3*((n:ℝ)+1)) :=
        mul_le_mul ih hFactor (abs_nonneg _) (by positivity)
      _ = _ := by simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; ring

set_option maxHeartbeats 4500000 in
theorem norm_iteratedFDeriv_realPower_le {p x P : ℝ} (hp : |p| ≤ 3) (hP : 1 ≤ P)
    (hx : x ∈ Icc P⁻¹ P) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ => t^p) x‖ ≤ (3:ℝ)^n*(n.factorial:ℝ)*P^(n+3) := by
  have hP₀ := zero_lt_one.trans_le hP
  have hx₀ : 0 < x := (inv_pos.mpr hP₀).trans_le hx.1
  have hxInv : x⁻¹ ≤ P := (inv_le_comm₀ hx₀ hP₀).2 hx.1
  have hPower : x^p ≤ P^3 := by
    rw [← Real.rpow_natCast]
    have hp' := abs_le.mp hp
    by_cases he : 0 ≤ p
    · exact (Real.rpow_le_rpow hx₀.le hx.2 he).trans
        (Real.rpow_le_rpow_of_exponent_le hP hp'.2)
    · have hn : 0 ≤ -p := neg_nonneg.mpr (le_of_not_ge he)
      have hn₃ : -p ≤ (3:ℝ) := by linarith only [hp'.1]
      rw [show p = -(-p) by ring,Real.rpow_neg hx₀.le,← Real.inv_rpow hx₀.le]
      exact (Real.rpow_le_rpow (inv_nonneg.mpr hx₀.le) hxInv hn).trans
        (Real.rpow_le_rpow_of_exponent_le hP (by simpa only [Nat.cast_ofNat] using hn₃))
  have hNd : x^(p-(n:ℝ)) ≤ P^(n+3) := by
    rw [Real.rpow_sub hx₀,Real.rpow_natCast,div_eq_mul_inv,← inv_pow,
      show n+3 = 3+n by omega,pow_add]
    exact mul_le_mul hPower (pow_le_pow_left₀ (inv_nonneg.mpr hx₀.le) hxInv n)
      (by positivity) (by positivity)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_realPower hx₀,
    Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx₀ _)]
  exact mul_le_mul (abs_realPowerCoefficient_le hp n) hNd (by positivity) (by positivity)

set_option maxHeartbeats 10500000 in
theorem lpNorm_positiveCoefficient_power {p P : ℝ} (hp : |p| ≤ 3) (hP : 1 ≤ P)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hRange : ∀ x, 1+f x ∈ Icc P⁻¹ P)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    {L : ℝ} (hL : 0 ≤ L) (hDw : ∀ i : Fin 3, ∀ x, ‖directional (axis i) w x‖ ≤ L*w x)
    {m : ℕ} (hm : 0 < m) {U V : ℝ} (hU : 1 ≤ U) (hV : 0 < V) :
    let μ := densityMeasure w
    let g (x : Space) := (1+f x)^p-1
    MemLp f ∞ μ → lpNorm f ∞ μ ≤ U →
    (∀ n ≤ m, MemLp (iteratedFDeriv ℝ n f) 2 μ) →
    (∀ n ≤ m, lpNorm (iteratedFDeriv ℝ n f) 2 μ ≤ V) →
    (MemLp g 2 μ ∧ lpNorm g 2 μ ≤ (3*P^4)*V) ∧
    (MemLp (iteratedFDeriv ℝ m g) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ m g) 2 μ ≤
        (Fintype.card (OrderedFinpartition m):ℝ)*((3:ℝ)^m*(m.factorial:ℝ)*P^(m+3))*
        (3:ℝ)^m*(2*(m:ℝ)+L)^((m:ℝ)^2/2)*U^m*V) := by
  intro μ g hfBoundedLp hfU hf₂ hfV
  let φ (x : ℝ) := (1+x)^p
  have hP₀ := zero_lt_one.trans_le hP
  have hPos (x : ℝ) (hx : x ∈ Icc P⁻¹ P) : 0 < x :=
    (inv_pos.mpr hP₀).trans_le hx.1
  have hφ (x : Space) : ContDiffAt ℝ ∞ φ (f x) := by
    have h := (contDiffAt_const.add contDiffAt_id :
      ContDiffAt ℝ ∞ (fun y : ℝ => 1+y) (f x))
    exact h.rpow_const_of_ne (hPos _ (hRange x)).ne'
  have hG : ContDiff ℝ ∞ (φ ∘ f) :=
    contDiff_iff_contDiffAt.mpr fun x => (hφ x).comp x hf.contDiffAt
  have h₀ : MemLp f 2 μ ∧ lpNorm f 2 μ ≤ V := by
    have hRep (x : Space) : ‖iteratedFDeriv ℝ 0 f x‖ = ‖f x‖ := norm_iteratedFDeriv_zero
    have hMem := (hf₂ 0 (Nat.zero_le _)).norm.ae_eq (Eventually.of_forall hRep)
    refine ⟨(memLp_norm_iff hf.continuous.aestronglyMeasurable).mp hMem,?_⟩
    have hfRep : (fun x => ‖iteratedFDeriv ℝ 0 f x‖) = fun x => ‖f x‖ := funext hRep
    rw [← lpNorm_norm hf.continuous.aestronglyMeasurable 2,← hfRep,
      lpNorm_norm (hf₂ 0 (Nat.zero_le _)).1 2]
    exact hfV 0 (Nat.zero_le m)
  have h1 : (1:ℝ) ∈ Icc P⁻¹ P := ⟨inv_le_one_of_one_le₀ hP,hP⟩
  have hDom (x : Space) : ‖g x‖ ≤ (3*P^4)*‖f x‖ := by
    have h := (convex_Icc (P⁻¹) P).norm_image_sub_le_of_norm_fderiv_le
      (f := fun t : ℝ => t^p) (fun y hy => (Real.contDiffAt_rpow_const_of_ne
        (n := (∞:ℕ∞ω)) (hPos y hy).ne').differentiableAt (by simp))
      (fun y hy => by
        have he := norm_iteratedFDeriv_realPower_le hp hP hy 1
        simpa only [norm_iteratedFDeriv_one,pow_one,Nat.factorial_one,Nat.cast_one,mul_one] using he)
      h1 (hRange x)
    simpa only [g,Real.one_rpow,add_sub_cancel_left] using h
  have hgm : AEStronglyMeasurable g μ := (hG.continuous.sub continuous_const).aestronglyMeasurable
  have hK : 0 ≤ 3*P^4 := by positivity
  have hMajor := h₀.1.norm.const_smul (3*P^4)
  have hMem : MemLp g 2 μ := hMajor.mono' hgm (Eventually.of_forall hDom)
  have hNorm : lpNorm g 2 μ ≤ (3*P^4)*V := by
    refine (lpNorm_mono_real hMajor hDom).trans ?_
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hK,lpNorm_norm h₀.1.1]
    exact mul_le_mul_of_nonneg_left h₀.2 hK
  refine ⟨⟨hMem,hNorm⟩,?_⟩
  have hBound (j : ℕ) (hj : j ≤ m) (x : Space) :
      ‖iteratedFDeriv ℝ j φ (f x)‖ ≤ (3:ℝ)^m*(m.factorial:ℝ)*P^(m+3) := by
    change ‖iteratedFDeriv ℝ j (fun y : ℝ => (1+y)^p) (f x)‖ ≤ _
    rw [iteratedFDeriv_comp_add_left (f := fun t : ℝ => t^p)]
    refine (norm_iteratedFDeriv_realPower_le hp hP (hRange x) j).trans ?_
    exact mul_le_mul
      (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hj)
        (by exact_mod_cast Nat.factorial_le hj) (by positivity) (by positivity))
      (pow_le_pow_right₀ hP (Nat.add_le_add_right hj _)) (by positivity) (by positivity)
  have hPower := lpNorm_nonlinearCoefficient_iteratedFDeriv hf φ hφ hw hw₀ hL hDw hm hU hV
    (show 0 ≤ (3:ℝ)^m*(m.factorial:ℝ)*P^(m+3) by positivity) hfBoundedLp hfU hf₂ hfV hBound
  have hEq : iteratedFDeriv ℝ m g = iteratedFDeriv ℝ m (φ ∘ f) := by
    change iteratedFDeriv ℝ m (φ ∘ f-(fun _ => (1:ℝ))) = _
    rw [iteratedFDeriv_sub (hG.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)) contDiff_const]
    funext x
    rw [iteratedFDeriv_const_of_ne hm.ne']
    simp only [sub_zero]
  rw [hEq]
  exact hPower

set_option maxHeartbeats 3500000 in
private theorem positiveSound_power_factor_le {P : ℝ} (hP : 2 ≤ P) (j : ℕ) :
    (if j = 0 then 3*P^4 else
      (Fintype.card (OrderedFinpartition j):ℝ)*((3:ℝ)^j*(j.factorial:ℝ)*P^(j+3))*
        (3:ℝ)^j*(2*(j:ℝ))^((j:ℝ)^2/2)*(P+1)^j) ≤
      P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3) := by
  have hP₀ : 0 ≤ P := by linarith
  by_cases h : j = 0
  · subst j
    have he : (3:ℝ) ≤ Real.exp 8 := by linarith only [Real.add_one_le_exp 8]
    norm_num
    exact (mul_le_mul_of_nonneg_right he (pow_nonneg hP₀ 4)).trans_eq (mul_comm _ _)
  rw [if_neg h]
  let x : ℝ := j
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hx₂ : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have h3 : (3:ℝ)^j ≤ Real.exp (2*x) := by
    have he : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
    rw [mul_comm (2:ℝ) x,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he j
  have hJ : (j.factorial:ℝ) ≤ Real.exp (x^2) := calc
    _ ≤ x^j := by dsimp only [x]; exact_mod_cast Nat.factorial_le_pow j
    _ ≤ (Real.exp x)^j := pow_le_pow_left₀ hx hx₂ j
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [x]; ring
  have hI : (2*x)^(x^2/2) ≤ Real.exp (x^3) := by
    have hE : 2*x ≤ Real.exp (2*x) := by linarith only [Real.add_one_le_exp (2*x)]
    calc
      _ ≤ (Real.exp (2*x))^(x^2/2) := Real.rpow_le_rpow (by positivity) hE (by positivity)
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  let A := (Fintype.card (OrderedFinpartition j):ℝ)*((3:ℝ)^j*(j.factorial:ℝ))*(3:ℝ)^j*(2*x)^(x^2/2)
  have hA : A ≤ Real.exp (x^3+3*x^2+6*x) := calc
    _ ≤ Real.exp (2*x+2*x^2)*(Real.exp (2*x)*Real.exp (x^2))*Real.exp (2*x)*Real.exp (x^3) :=
      mul_le_mul (mul_le_mul (mul_le_mul (card_flowPartitions_le_exp j)
        (mul_le_mul h3 hJ (by positivity) (by positivity)) (by positivity) (by positivity)) h3
        (by positivity) (by positivity)) hI (by positivity) (by positivity)
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hAP : A ≤ Real.exp (8*(x+1)^3) := hA.trans (Real.exp_le_exp.mpr (by
    nlinarith only [hx,sq_nonneg x,pow_nonneg hx 3]))
  have hP₁ : 1 ≤ P := by linarith
  have hP₂ : P+1 ≤ P^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) hP₀]
  have hPow : P^(j+3)*(P+1)^j ≤ P^(4*(j+1)) := calc
    _ ≤ P^(j+3)*(P^2)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hP₂ _) (by positivity)
    _ = P^(j+3+2*j) := by rw [pow_add P (j+3) (2*j),pow_mul P 2 j]
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by omega)
  calc
    _ = A*(P^(j+3)*(P+1)^j) := by dsimp only [A,x]; ring
    _ ≤ _ := (mul_le_mul hAP hPow (by positivity) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

set_option maxHeartbeats 8500000 in
/-- On the unweighted physical slice, coefficient power bounds are read in
the same coordinate derivatives used by the differentiated sound equation. -/
theorem lpNorm_positiveSound_power_coordinates {p P : ℝ} (hp : |p| ≤ 3) (hP : 2 ≤ P)
    {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (hRange : ∀ x, c x ∈ Icc P⁻¹ P)
    {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 < N)
    (h₂ : ∀ n ≤ m, MemLp (iteratedFDeriv ℝ n (fun x => c x-1)) 2 (volume : Measure Space))
    (hHigh : ∀ n ≤ m, lpNorm (iteratedFDeriv ℝ n (fun x => c x-1)) 2 volume ≤ N)
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    let G := orderedDerivative (I.map axis) (fun x => (c x)^p-1)
    MemLp G 2 (volume : Measure Space) ∧
      lpNorm G 2 volume ≤ P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)*N := by
  intro G
  let j := I.length
  let C := if j = 0 then 3*P^4 else
    (Fintype.card (OrderedFinpartition j):ℝ)*((3:ℝ)^j*(j.factorial:ℝ)*P^(j+3))*
      (3:ℝ)^j*(2*(j:ℝ))^((j:ℝ)^2/2)*(P+1)^j
  let f (x : Space) := c x-1
  let g (x : Space) := (c x)^p-1
  let w (_ : Space) : ℝ := 1
  have hw : densityMeasure w = (volume : Measure Space) := by
    have he : (fun x : Space => ENNReal.ofReal (w x)) = (1 : Space → ℝ≥0∞) :=
      funext fun _ => ENNReal.ofReal_one
    rw [densityMeasure,he,withDensity_one]
  have hf : ContDiff ℝ ∞ f := hc.sub contDiff_const
  have hP₁ : 1 ≤ P := by linarith
  have hPos (x : Space) : 0 < c x := (inv_pos.mpr (zero_lt_one.trans_le hP₁)).trans_le (hRange x).1
  have hg : ContDiff ℝ ∞ g := (hc.rpow_const_of_ne (fun x => (hPos x).ne')).sub contDiff_const
  have hr (x : Space) : 1+f x ∈ Icc P⁻¹ P := by
    change 1+(c x-1) ∈ _
    rw [show 1+(c x-1) = c x by ring]
    exact hRange x
  have hBound (x : Space) : ‖f x‖ ≤ P+1 := by
    change ‖c x-1‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg (hPos x).le,norm_one]
    exact add_le_add (hRange x).2 le_rfl
  have hBounded : MemLp f ∞ (volume : Measure Space) :=
    memLp_top_of_bound hf.continuous.aestronglyMeasurable (P+1) (Eventually.of_forall hBound)
  have hBoundedb : lpNorm f ∞ (volume : Measure Space) ≤ P+1 := by
    have hh := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure Space)) (Eventually.of_forall hBound)
    rw [← toReal_eLpNorm hBounded.1,eLpNorm_exponent_top,← ENNReal.toReal_ofReal (by linarith : 0 ≤ P+1)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have hPower (r : ℕ) (hr₀ : 0 < r) (hrm : r ≤ m) := by
    have hh := lpNorm_positiveCoefficient_power hp hP₁ hf hr (w := w) contDiff_const
      (fun _ => zero_le_one) (L := 0) le_rfl (fun i x => by simp [directional,w])
      hr₀ (U := P+1) (V := N) (by linarith) hN
    dsimp only at hh
    rw [hw] at hh
    specialize hh hBounded hBoundedb (fun n hn => h₂ n (hn.trans hrm)) (fun n hn => hHigh n (hn.trans hrm))
    have he : (fun x => (1+f x)^p-1) = g := by
      funext x
      change (1+(c x-1))^p-1 = (c x)^p-1
      rw [show 1+(c x-1) = c x by ring]
    rw [he] at hh
    simpa only [add_zero] using hh
  have hFactor : C ≤ P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3) := by
    have h₁ : (j:ℝ)+1 ≤ (m:ℝ)+1 := add_le_add (by exact_mod_cast hI) le_rfl
    refine (positiveSound_power_factor_le hP j).trans
      (mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hI))) ?_
        (Real.exp_pos _).le (by positivity))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ 3) (by norm_num))
  have hCoord : MemLp G 2 (volume : Measure Space) ∧ lpNorm G 2 volume ≤ C*N := by
    cases I with
    | nil =>
      simpa [G,C,j,orderedDerivative,g] using (hPower m hm le_rfl).1
    | cons i I =>
      have hj : 0 < j := by simp [j]
      obtain ⟨_,hMem,hNorm⟩ := hPower j hj hI
      let v : Fin j → Fin 3 := (i::I).get
      have hv : List.ofFn v = i::I := List.ofFn_get (i::I)
      have hPt (x : Space) : ‖G x‖ ≤ ‖iteratedFDeriv ℝ j g x‖ := by
        simpa only [hv,coordinateJet,G,g] using norm_coordinateJet_le_iteratedFDeriv hg j v x
      have hG : Continuous G :=
        continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hg.contDiffOn).continuousOn
      have hMemG := hMem.norm.mono' hG.aestronglyMeasurable (Eventually.of_forall hPt)
      refine ⟨hMemG,?_⟩
      have hPre := (lpNorm_mono_real hMem.norm hPt).trans_eq (lpNorm_norm hMem.1 2)
      exact hPre.trans (by simpa only [C,if_neg hj.ne'] using hNorm)
  exact ⟨hCoord.1,hCoord.2.trans (mul_le_mul_of_nonneg_right hFactor hN.le)⟩

set_option maxHeartbeats 6100000 in
/-- Apply the positive-power estimate directly to the coordinate
derivatives of the given coefficient, including the label mass. -/
theorem lpNorm_positivePower_coordinates_of_wordBound {p P : ℝ} (hp : |p| ≤ 3) (hP : 2 ≤ P)
    {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) (hRange : ∀ x, c x ∈ Icc P⁻¹ P)
    {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : 0 < N)
    (h : ∀ J : List (Fin 3), J.length ≤ m →
      let D := orderedDerivative (J.map axis) (fun x => c x-1)
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ N)
    (I : List (Fin 3)) (hI : I.length ≤ m) :
    let G := orderedDerivative (I.map axis) (fun x => (c x)^p-1)
    MemLp G 2 (volume : Measure Space) ∧
      lpNorm G 2 volume ≤ P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)*((3:ℝ)^m*N) := by
  have hBound (j : ℕ) (hj : j ≤ m) :=
    lpNorm_iteratedFDeriv_le_coordinateWords (hc.sub contDiff_const) j volume hN.le
      (fun J hJ => h J (hJ.symm ▸ hj))
  apply lpNorm_positiveSound_power_coordinates hp hP hc hRange hm (N := (3:ℝ)^m*N) (by positivity)
    (fun j hj => (hBound j hj).1) _ I hI
  intro j hj
  exact (hBound j hj).2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hN.le)

end ChaplyginBlowup.Sobolev
