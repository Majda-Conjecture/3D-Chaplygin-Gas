import ChaplyginBlowup.OuterScaleWidths
import ChaplyginBlowup.MassWeightedEstimate

/-! Low Newton inputs of a positive scheduled layer. The lower clock
is the actual activation floor and the upper clock is the physical end. -/

noncomputable section

namespace ChaplyginBlowup.Seed

open Helmholtz

/-- The positive clock gives both time costs at the next scale. The
scaled final time need only dominate the activation floor. -/
theorem outerPacket_time_cost_on_positive_window (n : ℕ) {z μ T : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (large : 1992 ≤ outerFastScale z n)
    (mach : μ⁻¹ ≤ Real.exp (outerFastScale z (n+1)))
    (floor : outerSlowWidth (outerFastScale z n) 0 ≤ μ*T) (clock : μ*T ≤ 1) :
    0 < T ∧ T ≤ Real.exp (outerFastScale z (n+1)) ∧ T⁻¹ ≤ Real.exp (outerFastScale z (n+1)) := by
  let v := outerFastScale z n
  have hv : 1 ≤ v := (by norm_num : (1:ℝ) ≤ 1992).trans large
  have hv₀ := zero_le_one.trans hv
  have hvp := zero_lt_one.trans_le hv
  have hFloor := outerSlowWidth_pos hv 0
  have hT : 0 < T := pos_of_mul_pos_right (hFloor.trans_le floor) hμ.le
  have low : outerSlowWidth v 0 ≤ T := floor.trans (mul_le_of_le_one_left hT.le hμ₁)
  have hTμ : T ≤ μ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hμ).mpr (by rwa [mul_comm])
  refine ⟨hT,hTμ.trans mach,?_⟩
  calc
    _ ≤ (outerSlowWidth v 0)⁻¹ := inv_anti₀ hFloor low
    _ = v^1992 := by change (((v^4)^498)⁻¹)⁻¹ = _; rw [inv_inv,← pow_mul]
    _ = Real.exp (1992*Real.log v) := by
      rw [mul_comm (1992:ℝ),Real.exp_mul,Real.exp_log hvp,Real.rpow_ofNat]
    _ ≤ Real.exp (outerFastScale z (n+1)) := by
      apply Real.exp_le_exp.mpr
      change 1992*Real.log v ≤ v^2
      have logv := (Real.log_le_sub_one_of_pos hvp).trans (sub_le_self v zero_le_one)
      exact (mul_le_mul_of_nonneg_left logv (by norm_num)).trans
        ((mul_le_mul_of_nonneg_right large hv₀).trans_eq (pow_two v).symm)

set_option maxHeartbeats 11000000 in
/-- Choose a uniform scalar cost for the selected correction radius and
the low inverse of a positive layer. The actual old and fast gradients
retain their Mach factors. The cost precedes the layer and its frequency. -/
theorem exists_outer_packet_exact_solver_scalar_cost
    (Cinv Csolver η ε Er Cv : ℝ) (hη : 0 < η) (hε : 0 < ε) (hCv : 0 ≤ Cv) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (n : ℕ) {z μ T Rprev Rmean : ℝ},
      0 < μ → μ ≤ 1 → 1992 ≤ outerFastScale z n →
      μ⁻¹ ≤ Real.exp (outerFastScale z (n+1)) →
      outerSlowWidth (outerFastScale z n) 0 ≤ μ*T → μ*T ≤ 1 →
      let y := outerFastScale z (n+1)
      let Jold := μ*(Cv*outerShearSize z (n+1))
      let Pfast := 2*(64*Real.exp 6+1)*μ*outerShearSize z (n+2)
      Rprev ≤ Real.exp (Er*y) → Rmean ≤ Real.exp (Er*y) →
      ∃ P₀ : ℝ, 2 ≤ P₀ ∧ T ≤ P₀ ∧ Csolver ≤ P₀ ∧ Cinv ≤ P₀ ∧ η⁻¹ ≤ P₀ ∧
        massEstimateConstant ≤ P₀ ∧ Jold+Pfast+2 ≤ P₀ ∧
        Rprev ≤ P₀^276 ∧ Rmean ≤ P₀^276 ∧ P₀^276 ≤ Real.exp (E*y) ∧
        T⁻¹ ≤ Real.exp (E*y) ∧ ε⁻¹ ≤ Real.exp (E*y) ∧ (64:ℝ) ≤ Real.exp (E*y) ∧
        1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ Real.exp (E*y) ∧
        Real.log η⁻¹ ≤ E*y ∧ Real.log (ε/8)⁻¹ ≤ E*y := by
  let Cfast := 2*(64*Real.exp 6+1)
  let Cvel := Cv+Cfast+2
  let A := 64+max 0 Er+max 0 Csolver+max 0 Cinv+η⁻¹+ε⁻¹+massEstimateConstant+
    (Cvel+1)+max 0 (Real.log (ε/8)⁻¹)
  let E := 276*A
  have hCfast : 0 ≤ Cfast := by dsimp only [Cfast]; positivity
  have hCvel : 0 ≤ Cvel := by dsimp only [Cvel]; linarith only [hCv,hCfast]
  have fixed : 64 ≤ A ∧ Er ≤ A ∧ Csolver ≤ A ∧ Cinv ≤ A ∧ η⁻¹ ≤ A ∧ ε⁻¹ ≤ A ∧
      massEstimateConstant ≤ A ∧ Cvel+1 ≤ A ∧ Real.log (ε/8)⁻¹ ≤ A := by
    dsimp only [A]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hCvel,inv_pos.mpr hη,inv_pos.mpr hε,massEstimateConstant_pos,
        le_max_left 0 Er,le_max_left 0 Csolver,le_max_left 0 Cinv,le_max_left 0 (Real.log (ε/8)⁻¹),
        le_max_right 0 Er,le_max_right 0 Csolver,le_max_right 0 Cinv,le_max_right 0 (Real.log (ε/8)⁻¹)]
  obtain ⟨f64,fEr,fSolver,fInv,fEta,fEps,fMass,fVel,fLog⟩ := fixed
  have hA : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 64).trans f64
  have hA₀ := zero_le_one.trans hA
  have hAE : A ≤ E := le_mul_of_one_le_left hA₀ (by norm_num)
  refine ⟨E,hA.trans hAE,?_⟩
  intro n z μ T Rprev Rmean hμ hμ₁ large mach floor clock y Jold Pfast prev mean
  obtain ⟨_,hTexp,hTinv⟩ := outerPacket_time_cost_on_positive_window n hμ hμ₁ large mach floor clock
  let v := outerFastScale z n
  have hv : 1 ≤ v := (by norm_num : (1:ℝ) ≤ 1992).trans large
  have hvy : v ≤ y := by
    change v ≤ v^2
    simpa only [pow_one] using pow_le_pow_right₀ hv (by decide : 1 ≤ 2)
  have hy := hv.trans hvy
  have hy₀ := zero_le_one.trans hy
  let P₀ := Real.exp (A*y)
  have const {x : ℝ} (hx : x ≤ A) : x ≤ P₀ :=
    (hx.trans (le_mul_of_one_le_right hA₀ hy)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hP : 2 ≤ P₀ := const ((by norm_num : (2:ℝ) ≤ 64).trans f64)
  have hPcap : P₀ ≤ Real.exp (E*y) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAE hy₀)
  have expY : Real.exp y ≤ P₀ := Real.exp_le_exp.mpr (le_mul_of_one_le_left hy₀ hA)
  have hOld : Jold ≤ Cv*Real.exp y := calc
    _ ≤ Cv*Real.exp v := mul_le_of_le_one_left (mul_nonneg hCv (Real.exp_nonneg _)) hμ₁
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hvy) hCv
  have hFast : Pfast ≤ Cfast*Real.exp y := by
    change Cfast*μ*Real.exp y ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_nonneg _) hμ₁) hCfast
  have hGrad : Jold+Pfast+2 ≤ P₀ := calc
    _ ≤ Cvel*Real.exp y := by
      dsimp only [Cvel]
      nlinarith only [hOld,hFast,Real.one_le_exp hy₀]
    _ ≤ Real.exp (Cvel*y)*Real.exp y := mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right hCvel hy).trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _))) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right fVel hy₀]
  have radiusPay {R : ℝ} (h : R ≤ Real.exp (Er*y)) : R ≤ P₀^276 :=
    (h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right fEr hy₀))).trans
      (le_self_pow₀ (one_le_two.trans hP) (by decide : 276 ≠ 0))
  have hWeight : 1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ) ≤ 8 := by
    have h := Real.rpow_le_self_of_one_le (show (1:ℝ) ≤ 5/4 by norm_num)
      (show (1:ℝ)/4 ≤ 1 by norm_num)
    norm_num at ⊢
    linarith only [h]
  have cost : A ≤ E*y := (le_mul_of_one_le_right hA₀ hy).trans (mul_le_mul_of_nonneg_right hAE hy₀)
  refine ⟨P₀,hP,hTexp.trans expY,const fSolver,const fInv,const fEta,const fMass,hGrad,
    radiusPay prev,radiusPay mean,?_,hTinv.trans (expY.trans hPcap),(const fEps).trans hPcap,
    (const f64).trans hPcap,(const (hWeight.trans ((by norm_num : (8:ℝ) ≤ 64).trans f64))).trans hPcap,?_,fLog.trans cost⟩
  · dsimp only [P₀,E]
    rw [← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat,mul_assoc]
    exact le_rfl
  · exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hη)).trans
      ((sub_le_self _ zero_le_one).trans (fEta.trans cost))

end ChaplyginBlowup.Seed
