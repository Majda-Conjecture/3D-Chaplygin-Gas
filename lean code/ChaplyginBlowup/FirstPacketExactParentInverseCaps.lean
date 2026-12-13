import ChaplyginBlowup.ExactParentMeasuredInverseBudget
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.SeedParticleFlowOnNewtonState
import ChaplyginBlowup.MassWeightedEstimate

/-! Use one parameter for the unweighted and weighted low-order inverse
of the actual first parent. Higher parent derivatives stay in their
separate Sobolev factor from the manuscript. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight TimeSobolev Helmholtz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 14500000 in
theorem exists_first_packet_parent_inverse_caps (bLin : ℕ) :
    ∃ C₀ C₁ : ℝ, 1 ≤ C₀ ∧ 0 < C₁ ∧
    ∀ {T R G Cw Cf C : ℝ} {f : Flow},
      (hT : 0 < T) → 1 ≤ G → 0 ≤ Cw → 0 ≤ Cf → 0 ≤ C →
      1+T+T⁻¹ ≤ Real.exp (506*G) →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let M := 1+max C massEstimateConstant
      let D := 510+Cw+Cf+C₀*(1+Cw)+Real.log M
      let v₀ := Function.uncurry f.v
      ∀ (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace),
      EqOn v v₀ S →
      (∀ (t : I) x, ‖v₀ (t,x)‖ ≤ 1) →
      WeightedSeedStateClass f T (5/4) R (Cw*G) →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)) S →
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) →
      (∀ t : I, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => flowSoundField f (t,x)) →
      ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ Cw*G ∧
        (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
          let E := (2*r)^2*Real.exp (C₁*(1+A)*3^16*(θ⁻¹)^15)
          ∀ m, manuscriptBackgroundSobolevNorm m Bg 0 0 ≤
            (1+Sobolev.angularFourierFactor*H*E)*weight m (A+θ*(1+A)) (2*r)) ∧
        ∀ {P : ℝ}, Real.exp (D*G) ≤ P →
          let Kv := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
          2 ≤ P ∧ 1+T+T⁻¹ ≤ P ∧ T ≤ P ∧ T/Real.pi ≤ P ∧
          C ≤ P ∧ massEstimateConstant ≤ P ∧ (3/4:ℝ)⁻¹ ≤ P ∧
          (∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ P ∧ ‖velocityJacobian v z‖ ≤ P) ∧
          Kv ≤ P ∧ 2*Kv ≤ P ∧ Real.exp (Cf*G) ≤ P ∧
          (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ P) ∧
          weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ 2*P := by
  obtain ⟨C₀,C₁,hC₀,hC₁,measured⟩ := WeightedSeedStateClass.measured_inverse_sobolev_cost bLin
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro T R G Cw Cf C f hT hG hCw hCf hC hTime I S M D v₀ v Bg same speed state smooth weak rep
  obtain ⟨H,r,A,hH,hr,hA,cost,low,high⟩ := measured hT (by norm_num : (0:ℝ) ≤ 5/4)
    state smooth Bg weak rep
  refine ⟨H,r,A,hH,hr,hA,cost,high,?_⟩
  intro P hP Kv
  have hp₀ := zero_le_one.trans hG
  have hMc : C ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hMm : massEstimateConstant ≤ M := (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hM : 1 ≤ M := le_add_of_nonneg_right (hC.trans (le_max_left _ _))
  have logM := Real.log_nonneg hM
  have qCost : 0 ≤ C₀*(1+Cw) := by positivity
  have pay {B : ℝ} (h : B ≤ D) : Real.exp (B*G) ≤ P :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hp₀)).trans hP
  have hP₂ : 2 ≤ P := calc
    _ ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    _ ≤ Real.exp (1*G) := Real.exp_le_exp.mpr (by simpa only [one_mul] using hG)
    _ ≤ _ := pay (by dsimp only [D]; linarith only [hCw,hCf,qCost,logM])
  have hTcost : 1+T+T⁻¹ ≤ P := hTime.trans
    (pay (by dsimp only [D]; linarith only [hCw,hCf,qCost,logM]))
  have htP : T ≤ P := (by linarith only [inv_nonneg.mpr hT.le,hTcost])
  have hpige : 1 ≤ Real.pi := by linarith only [Real.one_le_pi_div_two]
  have hpi : T/Real.pi ≤ P := (div_le_self hT.le hpige).trans htP
  have hMP : M ≤ P := calc
    _ = Real.exp (Real.log M) := (Real.exp_log (zero_lt_one.trans_le hM)).symm
    _ ≤ Real.exp (Real.log M*G) := Real.exp_le_exp.mpr (le_mul_of_one_le_right logM hG)
    _ ≤ P := pay (by dsimp only [D]; linarith only [hCw,hCf,qCost])
  obtain ⟨J,hJ,hLogJ,hJac⟩ := state.velocity_jacobian (by norm_num : (0:ℝ) ≤ 5/4)
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have Jle : 2*J ≤ P := calc
    _ = Real.exp (Real.log 2+Real.log J) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_log hJp]
    _ ≤ Real.exp ((1+Cw)*G) := by
      apply Real.exp_le_exp.mpr
      have log2 : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [log2,hLogJ,hG]
    _ ≤ _ := pay (by dsimp only [D]; linarith only [hCf,qCost,logM])
  have Jp : J ≤ P := (le_mul_of_one_le_left hJp.le (by norm_num)).trans Jle
  have hSub : Ioo (0:ℝ) T ×ˢ (univ : Set Space) ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have jac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ J :=
    ae_slab_of_forall_interior fun z hz => by
      change ‖fderiv ℝ (fun x => v (z.1,x)) z.2‖ ≤ J
      rw [eq_spatial_slice_of_eqOn same (hSub hz).1]
      exact hJac ⟨z.1,(hSub hz).1⟩ z.2
  have hVel : ∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ 1 :=
    ae_slab_of_forall_interior fun z hz => by
      rw [same (hSub hz)]
      exact speed ⟨z.1,(hSub hz).1⟩ z.2
  have KJ : Kv ≤ J := by
    by_cases hm : AEStronglyMeasurable (velocityJacobian v) (slabVolume T)
    · dsimp only [Kv]
      rw [← toReal_eLpNorm hm,eLpNorm_exponent_top]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound jac)).trans_eq
        (ENNReal.toReal_ofReal hJp.le)
    · simp [Kv,lpNorm_of_not_aestronglyMeasurable hm,hJp.le]
  have hLow : weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ P := by
    apply low.trans
    have ee : C₀*(1+Cw*G) ≤ (C₀*(1+Cw))*G := by
      nlinarith only [mul_le_mul_of_nonneg_left hG (zero_le_one.trans hC₀)]
    exact (Real.exp_le_exp.mpr ee).trans
      (pay (by dsimp only [D]; linarith only [hCw,hCf,logM]))
  refine ⟨hP₂,hTcost,htP,hpi,hMc.trans hMP,hMm.trans hMP,
    (by norm_num : (3/4:ℝ)⁻¹ ≤ 2).trans hP₂,?_,KJ.trans Jp,
    (mul_le_mul_of_nonneg_left KJ zero_le_two).trans Jle,
    pay (by dsimp only [D]; linarith only [hCw,qCost,logM]),?_,?_⟩
  · filter_upwards [hVel,jac] with z hv hJz
    exact ⟨hv.trans (one_le_two.trans hP₂),hJz.trans Jp⟩
  · intro t x
    change ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ P
    rw [eq_spatial_slice_of_eqOn same t.property]
    exact (hJac t x).trans Jp
  · exact hLow.trans (le_mul_of_one_le_left (zero_le_two.trans hP₂) (by norm_num))

end ChaplyginBlowup.Seed
