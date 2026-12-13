import ChaplyginBlowup.SeedClosedLabelInverseJacobian
import ChaplyginBlowup.SeedInverseMatrixClosedForms
import ChaplyginBlowup.SeedWeightedMatrixRateProducts

/-! Estimate all three time grades of the inverse material matrix on
the original closed interval, using the inverse-matrix identities in
eq:flow-time-chain and the spatial Leibniz estimates. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 9500000 in
theorem weighted_inverse_label_jacobian_time_jets {T a R H K A r : ℝ} {X v : SpaceTime → Space}
    (ht : 0 < T) (ha : 0 ≤ a) (hH : 1 ≤ H) (hK : 1 ≤ K) (hA : 0 ≤ A) (hr : 1 ≤ r)
    (flow : ClosedSlabFlowRegularity T X v) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let F (i : Fin 3) (t : I) (x : Space) :=
      iteratedDerivWithin i.val (fun q => velocityJacobian X (q,x)-1) I (t:ℝ)
    let G (i : Fin 3) (t : I) (x : Space) :=
      iteratedDerivWithin i.val (fun q => inverseFlowJacobian X (q,x)-1) I (t:ℝ)
    let r' := r*(K*H+2)*Real.exp A
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ v S →
    (∀ (t : I) x, ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
    (∀ i t, weightedMatrixSpatialJets a R A r H (F i t)) →
    ∀ i t, weightedMatrixSpatialJets a R A r' (200*K^3*H^2) (G i t) := by
  intro I S F G r' smoothX smoothV cap data i t
  have hH₀ := zero_le_one.trans hH
  have hK₀ := zero_le_one.trans hK
  have hr₀ := zero_le_one.trans hr
  have KHr : 1 ≤ K*H+2 :=
    (one_le_mul_of_one_le_of_one_le hK hH).trans (le_add_of_nonneg_right (by norm_num))
  have radius_ge : r ≤ r' := by
    change r ≤ r*(K*H+2)*Real.exp A
    exact (le_mul_of_one_le_right hr₀ KHr).trans
      (le_mul_of_one_le_right (mul_nonneg hr₀ (zero_le_one.trans KHr)) (Real.one_le_exp hA))
  have radius_pos := hr₀.trans radius_ge
  let W (x : Space) := inverseFlowJacobian X (t,x)
  have inv : ContDiff ℝ ∞ W ∧
      ∀ j x, ‖iteratedFDeriv ℝ j W x‖ ≤ K*weight j A r' := by
    exact closed_label_inverse_jacobian_jets (a := a) (R := R) ht ha hH hK hA hr flow smoothX cap
      (fun q m x => by simpa only [F,Fin.val_zero,iteratedDerivWithin_zero] using (data 0 q m).2.2 x) t
  obtain ⟨smoothW,Wclass⟩ := inv
  let f₀ := F 0 t
  let f₁ := F 1 t
  let f₂ := F 2 t
  let u (z : SpaceTime) := velocityJacobian X z-(1:FlowMatrix)
  have smoothU : ContDiffOn ℝ ∞ u S :=
    (closedSlab_spatialJacobian_time_derivative ht smoothX).1.sub contDiffOn_const
  obtain ⟨s₁,s₂⟩ := closed_slab_first_two_time_derivatives ht smoothU
  have sl {U : SpaceTime → FlowMatrix} (reg : ContDiffOn ℝ ∞ U S) :
      ContDiff ℝ ∞ (fun x => U (t,x)) :=
    reg.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have sF₀ : ContDiff ℝ ∞ f₀ := by
    simpa only [f₀,F,u,Fin.val_zero,iteratedDerivWithin_zero] using sl smoothU
  have sF₁ : ContDiff ℝ ∞ f₁ := by
    simpa only [f₁,F,u,show (1:Fin 3).val=1 from rfl,iteratedDerivWithin_one] using sl s₁
  have sF₂ : ContDiff ℝ ∞ f₂ := by
    simpa only [f₂,F,u,show (2:Fin 3).val=2 from rfl,iteratedDerivWithin_succ (n := 1),
      iteratedDerivWithin_one] using sl s₂
  have fData (j : Fin 3) : weightedMatrixSpatialJets a R A r' H (F j t) :=
    (data j t).enlarge hr₀ radius_ge hH₀ le_rfl
  let U (x : Space) := f₁ x*W x
  let V (x : Space) := f₂ x*W x
  let P (x : Space) := U x*U x
  have sU : ContDiff ℝ ∞ U := by simpa only [U,flowMatrix_mul_eq_comp] using sF₁.clm_comp smoothW
  have sV : ContDiff ℝ ∞ V := by simpa only [V,flowMatrix_mul_eq_comp] using sF₂.clm_comp smoothW
  have sP : ContDiff ℝ ∞ P := by simpa only [P,flowMatrix_mul_eq_comp] using sU.clm_comp sU
  have UData : weightedMatrixSpatialJets a R A r' (3*K*H) U :=
    (fData 1).mul_right smoothW sF₁ hK₀ hH₀ hA radius_pos Wclass
  have VData : weightedMatrixSpatialJets a R A r' (3*K*H) V :=
    (fData 2).mul_right smoothW sF₂ hK₀ hH₀ hA radius_pos Wclass
  have u₀ : 0 ≤ 3*K*H := by positivity
  have PData : weightedMatrixSpatialJets a R A r' (3*(3*K*H)*(3*K*H)) P :=
    UData.mul_left sU sU u₀ u₀ hA radius_pos (UData.unweighted ha)
  have cap₀ := ((fData 0).mul_left smoothW sF₀ hK₀ hH₀ hA radius_pos Wclass).neg
  have cap₁ := (UData.mul_left smoothW sU hK₀ u₀ hA radius_pos Wclass).neg
  have sWP : ContDiff ℝ ∞ (fun x => W x*P x) := by
    simpa only [flowMatrix_mul_eq_comp] using smoothW.clm_comp sP
  have sWV : ContDiff ℝ ∞ (fun x => W x*V x) := by
    simpa only [flowMatrix_mul_eq_comp] using smoothW.clm_comp sV
  have cap₂ := (PData.mul_left smoothW sP hK₀ (by positivity) hA radius_pos Wclass).two_smul_sub
    (VData.mul_left smoothW sV hK₀ u₀ hA radius_pos Wclass) sWP sWV
  have hh : H ≤ H^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : (1:ℕ) ≤ 2)
  have a₀ : 3*K*H ≤ 200*K^3*H^2 := by
    have hk : K ≤ K^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : (1:ℕ) ≤ 3)
    have h := mul_le_mul hk hh hH₀ (pow_nonneg hK₀ 3)
    linarith only [h,show 0 ≤ K^3*H^2 by positivity]
  have a₁ : 3*K*(3*K*H) ≤ 200*K^3*H^2 := by
    have hk := pow_le_pow_right₀ hK (show 2 ≤ 3 by omega)
    have h := mul_le_mul hk hh hH₀ (pow_nonneg hK₀ 3)
    linarith only [h,show 0 ≤ K^3*H^2 by positivity]
  have a₂ : 2*(3*K*(3*(3*K*H)*(3*K*H)))+3*K*(3*K*H) ≤ 200*K^3*H^2 := by
    have hk := pow_le_pow_right₀ hK (show 2 ≤ 3 by omega)
    have h := mul_le_mul hk hh hH₀ (pow_nonneg hK₀ 3)
    linarith only [h,show 0 ≤ K^3*H^2 by positivity]
  have identities (x : Space) := closed_inverse_deformation_forms ht flow smoothV t x
  fin_cases i
  · have read : G 0 t = -(fun x => W x*f₀ x) := by
      funext x
      simpa only [G,F,Fin.val_zero,iteratedDerivWithin_zero,Pi.neg_apply,W,f₀] using (identities x).1
    change weightedMatrixSpatialJets a R A r' (200*K^3*H^2) (G 0 t)
    rw [read]
    exact cap₀.enlarge radius_pos le_rfl (by positivity) a₀
  · have read : G 1 t = -(fun x => W x*U x) := by
      funext x
      simpa only [G,F,show (1:Fin 3).val=1 from rfl,iteratedDerivWithin_one,Pi.neg_apply,W,U,f₁]
        using (identities x).2.1
    change weightedMatrixSpatialJets a R A r' (200*K^3*H^2) (G 1 t)
    rw [read]
    exact cap₁.enlarge radius_pos le_rfl (by positivity) a₁
  · have read : G 2 t = (2:ℝ) • (fun x => W x*P x)-(fun x => W x*V x) := by
      funext x
      simpa only [G,F,show (2:Fin 3).val=2 from rfl,show (1:Fin 3).val=1 from rfl,
        iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,Pi.sub_apply,Pi.smul_apply,W,P,V,U,f₁,f₂]
        using (identities x).2.2
    change weightedMatrixSpatialJets a R A r' (200*K^3*H^2) (G 2 t)
    rw [read]
    exact cap₂.enlarge radius_pos le_rfl (by positivity) a₂

end ChaplyginBlowup.Seed
