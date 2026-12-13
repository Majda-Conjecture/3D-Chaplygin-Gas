import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.L2MeasureComparison
import ChaplyginBlowup.L2OperatorFieldLimits
import ChaplyginBlowup.ProductL2Slices

/-! The zero-order Eulerian displacement and rate use the same two
kinematic fields as the weighted Jacobi solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10500000 in
theorem OrdinaryJacobiSolution.exists_eulerianBaseNorms
    {T C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    (S : OrdinaryJacobiSolution X v ρ b F)
    (hLower : slabVolume T ≤ ENNReal.ofReal C • slabMassMeasure T ρ)
    {γ : SpaceTime → ℝ} (mγ : AEStronglyMeasurable γ (slabVolume T))
    (hγ : ∀ᵐ z ∂slabVolume T, |γ z| ≤ K) :
    ∃ U V : TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U t x = S.kinematics.ξ (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V t x = S.kinematics.Dξ (t,x)-γ (t,x) • S.kinematics.ξ (t,x)) ∧
      ‖U‖ ≤ Real.sqrt C*‖S.kinematics.ξ‖ ∧
      ‖V‖ ≤ Real.sqrt C*(‖S.kinematics.Dξ‖+K*‖S.kinematics.ξ‖) := by
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  have hμ : slabVolume T = μ := slabVolume_eq_prod T
  rw [hμ] at hLower mγ hγ
  obtain ⟨L,hL,hRep⟩ := exists_L2_measureComparison (E := Space) hC hLower
  let P (z : SpaceTime) := γ z • ContinuousLinearMap.id ℝ Space
  have mP : AEStronglyMeasurable P μ := mγ.smul aestronglyMeasurable_const
  have hP : ∀ᵐ z ∂μ, ‖P z‖ ≤ K := by
    filter_upwards [hγ] with z hz
    rw [show P z = γ z • ContinuousLinearMap.id ℝ Space from rfl,norm_smul,Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left norm_id_le (abs_nonneg _)).trans_eq (mul_one _)).trans hz
  let hMP : MemLp P ∞ μ := memLp_top_of_bound mP K hP
  let B := boundedL2Multiplier hMP
  let A := L S.kinematics.ξ
  let D := L S.kinematics.Dξ
  let R := D-B A
  let e := productL2Slices (E := Space) (μ := τ) (ν := (volume : Measure Space))
  have ha : (A : SpaceTime → Space) =ᵐ[μ] S.kinematics.ξ := hRep _
  have hd : (D : SpaceTime → Space) =ᵐ[μ] S.kinematics.Dξ := hRep _
  have hr : (R : SpaceTime → Space) =ᵐ[μ] fun z =>
      S.kinematics.Dξ z-γ z • S.kinematics.ξ z := by
    filter_upwards [hd,ha,Lp.coeFn_sub D (B A),boundedL2Multiplier_ae hMP A] with z hz ha' hs hB
    change R z = _
    rw [show R z = D z-(B A) z from hs,hz,show (B A) z = P z (A z) from hB,ha'] <;> rfl
  have hB : ‖B‖ ≤ K := boundedL2Multiplier_norm_le hMP hK hP
  have hA : ‖A‖ ≤ Real.sqrt C*‖S.kinematics.ξ‖ := L.le_of_opNorm_le hL _
  have hD : ‖D‖ ≤ Real.sqrt C*‖S.kinematics.Dξ‖ := L.le_of_opNorm_le hL _
  refine ⟨e A,e R,?_,?_,?_,?_⟩
  · filter_upwards [productL2Slices_ae A,Measure.ae_ae_eq_curry_of_prod ha] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.trans hx'
  · filter_upwards [productL2Slices_ae R,Measure.ae_ae_eq_curry_of_prod hr] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.trans hx'
  · rw [show ‖e A‖ = ‖A‖ from e.norm_map _]
    exact hA
  · rw [show ‖e R‖ = ‖R‖ from e.norm_map _]
    refine (norm_sub_le D (B A)).trans ((add_le_add hD ((B.le_of_opNorm_le hB A).trans
      (mul_le_mul_of_nonneg_left hA hK))).trans_eq ?_)
    ring

set_option maxHeartbeats 6500000 in
theorem OrdinaryJacobiSolution.exists_eulerianBaseInverseBound
    {T C K ell κ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hEll : 0 < ell) (hκ : 0 < κ)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    (S : OrdinaryJacobiSolution X v ρ b F)
    (hLower : slabVolume T ≤ ENNReal.ofReal C • slabMassMeasure T ρ)
    {γ : SpaceTime → ℝ} (mγ : AEStronglyMeasurable γ (slabVolume T))
    (hγ : ∀ᵐ z ∂slabVolume T, |γ z| ≤ K)
    (hRate : ‖S.kinematics.Dξ‖ ≤ (ell/κ)*‖F‖)
    (hDisp : ‖S.kinematics.ξ‖ ≤ ell*‖S.kinematics.Dξ‖) :
    ∃ U V : TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U t x = S.kinematics.ξ (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V t x = S.kinematics.Dξ (t,x)-γ (t,x) • S.kinematics.ξ (t,x)) ∧
      ‖V‖+ell⁻¹*‖U‖ ≤ (Real.sqrt C*(2+K*ell)*(ell/κ))*‖F‖ := by
  obtain ⟨U,V,hU,hV,hUbound,hVbound⟩ := S.exists_eulerianBaseNorms hC hK hLower mγ hγ
  refine ⟨U,V,hU,hV,?_⟩
  let d := ‖S.kinematics.Dξ‖
  have hSqrt := Real.sqrt_nonneg C
  have hMult : 0 ≤ Real.sqrt C*(2+K*ell) := by positivity
  calc
    _ ≤ Real.sqrt C*(d+K*‖S.kinematics.ξ‖)+ell⁻¹*(Real.sqrt C*‖S.kinematics.ξ‖) :=
      add_le_add hVbound (mul_le_mul_of_nonneg_left hUbound (inv_nonneg.mpr hEll.le))
    _ ≤ Real.sqrt C*(d+K*(ell*d))+ell⁻¹*(Real.sqrt C*(ell*d)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDisp hK)) hSqrt)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDisp hSqrt) (inv_nonneg.mpr hEll.le))
    _ = (Real.sqrt C*(2+K*ell))*d := by field_simp [hEll.ne'] <;> ring
    _ ≤ (Real.sqrt C*(2+K*ell))*((ell/κ)*‖F‖) := mul_le_mul_of_nonneg_left hRate hMult
    _ = _ := by ring

end ChaplyginBlowup.Acoustic

