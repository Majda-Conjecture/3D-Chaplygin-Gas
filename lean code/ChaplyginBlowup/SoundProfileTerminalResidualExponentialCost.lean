import ChaplyginBlowup.SoundProfileTerminalStateResidual
import ChaplyginBlowup.SoundProfileResidualUniformBudget

/-! The terminal state's measured arrays and the same normalized
residual have an explicit common cost before frequency selection. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13000000 in
theorem closedProfileResidualCoefficientCost_nonneg (N k j : ℕ)
    (C B : ℕ → ℝ) (HV H : ℕ → ℕ → ℝ) (hC : ∀ i ≤ j, 0 ≤ C i ∧ 0 ≤ B i)
    (hHV : ∀ i ∈ Icc 1 N, ∀ b ≤ j, 0 ≤ HV i b)
    (hH : ∀ i ∈ Icc 1 N, ∀ b ≤ j+1, 0 ≤ H i b) :
    0 ≤ closedProfileResidualCoefficientCost N k j C B HV H := by
  unfold closedProfileResidualCoefficientCost
  dsimp only
  refine add_nonneg (add_nonneg (sum_nonneg ?_) (sum_nonneg ?_)) (sum_nonneg ?_)
  · intro i hif
    have hi := (mem_filter.mp hif).1
    refine add_nonneg (hH i hi _ le_rfl) (mul_nonneg (by norm_num) (sum_nonneg ?_))
    intro b hb
    exact mul_nonneg (hC b (Nat.le_of_lt_succ (mem_range.mp hb))).1
      (hH i hi _ ((Nat.sub_le _ _).trans (Nat.le_succ _)))
  · intro i hif
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp (mem_filter.mp hif).1
    refine mul_nonneg (by norm_num) (sum_nonneg ?_)
    intro b hb
    exact mul_nonneg (hHV _ hi₁ _ (Nat.le_of_lt_succ (mem_range.mp hb)))
      (hH _ hi₂ _ ((Nat.sub_le _ _).trans (Nat.le_succ _)))
  · intro i hif
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp (mem_filter.mp hif).1
    apply sum_nonneg
    intro b hb
    have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
    refine mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg ?_))
      (hH _ hi₂ _ ((Nat.sub_le _ _).trans (Nat.le_succ _)))
    intro u hu
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg zero_le_two
      (hC u ((Nat.le_of_lt_succ (mem_range.mp hu)).trans hb')).2))
      (hHV _ hi₁ _ ((Nat.sub_le _ _).trans hb'))

set_option maxHeartbeats 17500000 in
theorem ClosedSoundProfilePrefix.stateAndResidualCost_le_exp {T a R Peak U : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Set.Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp leading)
    (hU : 1 ≤ U) (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (C B Hparent : ℕ → ℝ) (hCB : ∀ j ≤ 2, (0 ≤ C j ∧ C j ≤ Real.exp U) ∧ (0 ≤ B j ∧ B j ≤ Real.exp U))
    (hPar : ∀ j ≤ 3, 0 ≤ Hparent j ∧ Hparent j ≤ Real.exp U)
    (hCaps : ∀ i ∈ Finset.Icc 1 N, ∀ j ≤ 3, P.meanCap i j ≤ Real.exp U ∧ P.oscillationCap i j ≤ Real.exp U) :
    let levels := Finset.Icc 1 N
    let powers := Finset.Icc N (2*N)
    let wt (i j : ℕ) := P.meanCap i j+Peak*P.oscillationCap i j
    let Sc (j : ℕ) := Hparent j+∑ i ∈ levels, wt i j
    let Rc (j : ℕ) := ∑ k ∈ powers, closedProfileResidualCoefficientCost N k j C B wt wt
    let HC := (∑ j ∈ range 4, Sc j)+(∑ j ∈ range 3, |Rc j|)
    0 ≤ HC ∧ HC ≤ Real.exp ((1020+3*((N:ℝ)+1))*U) := by
  intro levels powers wt Sc Rc HC
  let Q := (N:ℝ)+1
  let E := Real.exp (3*U)
  have hU₀ := zero_le_one.trans hU
  have hU₂ : U ≤ 2*U := by linarith only [hU₀]
  have hU₃ : U ≤ 3*U := by linarith only [hU₀]
  have hE₁ : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE₀ := zero_le_one.trans hE₁
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQ₀ := zero_le_one.trans hQ
  have hQ2 : Q ≤ Q^2 := by simpa only [pow_two] using le_mul_of_one_le_left hQ₀ hQ
  have hQ3 : Q ≤ Q^3 := by simpa only [pow_one] using pow_le_pow_right₀ hQ (by decide : 1 ≤ 3)
  have hE3 : E ≤ E^3 := by simpa only [pow_one] using pow_le_pow_right₀ hE₁ (by decide : 1 ≤ 3)
  have hB (i : ℕ) (hi : i ∈ levels) (j : ℕ) (hj : j ≤ 3) : 0 ≤ wt i j ∧ wt i j ≤ E := by
    obtain ⟨hm,ho⟩ := P.caps_nonneg i j
    obtain ⟨hmU,hoU⟩ := hCaps i hi j hj
    have hProd : Peak*P.oscillationCap i j ≤ Real.exp (2*U) := by
      rw [two_mul,Real.exp_add]
      exact mul_le_mul hPeakU hoU ho (Real.exp_nonneg _)
    refine ⟨add_nonneg hm (mul_nonneg hPeak ho),?_⟩
    calc
      _ ≤ Real.exp (2*U)+Real.exp (2*U) := add_le_add (hmU.trans (Real.exp_le_exp.mpr hU₂)) hProd
      _ = Real.exp (2*U)*2 := by ring
      _ ≤ Real.exp (2*U)*Real.exp U := mul_le_mul_of_nonneg_left
        (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hU)) (Real.exp_nonneg _)
      _ = E := by rw [← Real.exp_add]; apply congrArg Real.exp; ring
  have hSc (j : ℕ) (hj : j ≤ 3) : 0 ≤ Sc j ∧ Sc j ≤ Q*E := by
    have hSum := sum_le_sum (fun i hi => (hB i hi j hj).2)
    have hNon := sum_nonneg (fun i hi => (hB i hi j hj).1)
    refine ⟨add_nonneg (hPar j hj).1 hNon,?_⟩
    refine (add_le_add ((hPar j hj).2.trans (Real.exp_le_exp.mpr hU₃)) hSum).trans_eq ?_
    simp only [sum_const,nsmul_eq_mul,levels,Nat.card_Icc,Nat.add_sub_cancel]
    dsimp only [Q]
    ring
  have hRc (j : ℕ) (hj : j ≤ 2) : 0 ≤ Rc j ∧ Rc j ≤ 325*Q^3*E^3 := by
    have hCoe (k : ℕ) : 0 ≤ closedProfileResidualCoefficientCost N k j C B wt wt :=
      closedProfileResidualCoefficientCost_nonneg N k j C B wt wt
        (fun b hb => ⟨(hCB b (hb.trans hj)).1.1,(hCB b (hb.trans hj)).2.1⟩)
        (fun i hi b hb => (hB i hi b ((hb.trans hj).trans (by decide))).1)
        (fun i hi b hb => (hB i hi b (hb.trans (Nat.succ_le_succ hj))).1)
    have hLift := Real.exp_le_exp.mpr hU₃
    have hUpper (k : ℕ) : closedProfileResidualCoefficientCost N k j C B wt wt ≤ 325*Q^2*E^3 := by
      refine (closedProfileResidualCoefficientCost_le_common N k j hE₁ C B wt wt
        (fun b hb => let h := (hCB b (hb.trans hj)).1; ⟨h.1,h.2.trans hLift⟩)
        (fun b hb => let h := (hCB b (hb.trans hj)).2; ⟨h.1,h.2.trans hLift⟩)
        (fun i hi b hb => hB i hi b ((hb.trans hj).trans (by decide)))
        (fun i hi b hb => hB i hi b (hb.trans (Nat.succ_le_succ hj)))).trans ?_
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hE₀ _)
      have hjR : (j:ℝ) ≤ 2 := by exact_mod_cast hj
      have hSq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (j:ℝ)+1)
        (show (j:ℝ)+1 ≤ 3 by linarith only [hjR]) 2
      have hn : (N:ℝ) ≤ Q := le_add_of_nonneg_right zero_le_one
      have hₙ := pow_le_pow_left₀ (Nat.cast_nonneg N) hn 2
      have hₙ' := hn.trans hQ2
      have hSlow : 1+36*((j:ℝ)+1) ≤ 109 := by linarith only [hjR]
      have hFast : 18*((j:ℝ)+1)+18*((j:ℝ)+1)^2 ≤ 216 := by linarith only [hjR,hSq]
      nlinarith only [mul_le_mul hₙ' hSlow (by positivity) (sq_nonneg Q),
        mul_le_mul hₙ hFast (by positivity) (sq_nonneg Q)]
    refine ⟨sum_nonneg (fun k _ => hCoe k),(sum_le_sum (fun k _ => hUpper k)).trans_eq ?_⟩
    have hc : powers.card = N+1 := by dsimp only [powers]; rw [Nat.card_Icc]; omega
    simp only [sum_const,nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one]
    dsimp only [Q]
    ring
  have hHC : HC ≤ 1000*Q^3*E^3 := by
    have hS := sum_le_sum (s := range 4) (fun j hj => (hSc j (Nat.le_of_lt_succ (mem_range.mp hj))).2)
    have hR : ∑ j ∈ range 3, |Rc j| ≤ ∑ _j ∈ range 3, 325*Q^3*E^3 := by
      apply sum_le_sum
      intro j hj
      have h := hRc j (by simpa only [mem_range, Nat.lt_succ_iff] using hj)
      rw [abs_of_nonneg h.1]
      exact h.2
    have hQe := mul_le_mul hQ3 hE3 hE₀ (pow_nonneg hQ₀ _)
    dsimp only [HC]
    refine (add_le_add hS hR).trans ?_
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    nlinarith only [hQe,show 0 ≤ Q^3*E^3 by positivity]
  refine ⟨add_nonneg (sum_nonneg (fun j hj => (hSc j (Nat.le_of_lt_succ (mem_range.mp hj))).1))
    (sum_nonneg fun j _ => abs_nonneg _),hHC.trans ?_⟩
  have hQexp : Q^3 ≤ Real.exp (3*Q) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hQ₀ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp Q)) _
  have hK : (1000:ℝ) ≤ Real.exp 1000 := by linarith only [Real.add_one_le_exp (1000:ℝ)]
  have hEexp : E^3 = Real.exp (9*U) := by
    dsimp only [E]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hEexp]
  calc
    _ ≤ Real.exp 1000*Real.exp (3*Q)*Real.exp (9*U) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hK hQexp (pow_nonneg hQ₀ _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hU (show 0 ≤ 1011+3*Q by positivity)]

end ChaplyginBlowup.Acoustic
