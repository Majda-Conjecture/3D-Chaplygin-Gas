import ChaplyginBlowup.ManuscriptNewtonTrialRadialEnvelope
import ChaplyginBlowup.AcousticFluxDerivatives
import ChaplyginBlowup.SoundProfileJet
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! Read all six quantities in the trial radial budget directly from the
physical graph of one sound state, including its original relative mass residual. -/
noncomputable section
open Set ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic

theorem newtonFirstOrderCoefficients_eqOn_of_closed_agreement {T : ℝ}
    {C c : SpaceTime → ℝ} {V v : SpaceTime → Space}
    (hc : EqOn C c (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hv : EqOn V v (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    EqOn (newtonFirstOrderCoefficients C V) (newtonFirstOrderCoefficients c v)
      (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := by
  intro z hz
  obtain ⟨dc,dv,jac,mass,_⟩ := physical_coefficients_eqOn_of_closed_background hc hv
  simp only [newtonFirstOrderCoefficients,timePartial,dc hz,dv hz,jac hz,mass hz,
    eq_spatial_slice_of_eqOn hc (Ioo_subset_Icc_self hz.1)]

theorem newtonFirstOrderCoefficients_le_of_state_derivative
    {U : SpaceTime → SoundState} {z : SpaceTime} (reg : DifferentiableAt ℝ U z)
    {d V J : ℝ} (hd : 0 < d) (sound : d ≤ (U z).snd) (speed : ‖(U z).fst‖ ≤ V)
    (jet : ‖fderiv ℝ U z‖ ≤ J) (i : Fin 6) :
    newtonFirstOrderCoefficients (fun y => (U y).snd) (fun y => (U y).fst) z i ≤
      (5+(1+V)/d)*J := by
  let c (y : SpaceTime) := (U y).snd
  let v (y : SpaceTime) := (U y).fst
  have hv := reg.fst
  have hc := reg.snd
  have jp : 0 ≤ J := (norm_nonneg _).trans jet
  have vp : 0 ≤ V := (norm_nonneg _).trans speed
  have projected {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (π : SoundState →L[ℝ] F) (hπ : ‖π‖ ≤ 1) : ‖fderiv ℝ (π ∘ U) z‖ ≤ J := by
    rw [(π.hasFDerivAt.comp z reg.hasFDerivAt).fderiv]
    exact (π.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right hπ (norm_nonneg _)).trans (by simpa using jet))
  have cd : ‖fderiv ℝ c z‖ ≤ J := projected (snd ℝ Space ℝ) (norm_snd_le ..)
  have vd : ‖fderiv ℝ v z‖ ≤ J := projected (fst ℝ Space ℝ) (norm_fst_le ..)
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpaceTime → F}
      (df : DifferentiableAt ℝ f z) (cap : ‖fderiv ℝ f z‖ ≤ J) :
      ‖fderiv ℝ (fun x => f (z.1,x)) z.2‖ ≤ J := by
    have eq : fderiv ℝ (fun x => f (z.1,x)) z.2 = (fderiv ℝ f z).comp (inr ℝ ℝ Space) :=
      (df.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
    rw [eq]
    apply opNorm_le_bound _ jp
    intro u
    change ‖fderiv ℝ f z (0,u)‖ ≤ _
    apply ((fderiv ℝ f z).le_opNorm _).trans
    simpa using mul_le_mul_of_nonneg_right cap (norm_nonneg u)
  have tc : |timePartial c z| ≤ J := (show ‖fderiv ℝ c z (1,0)‖ ≤ ‖fderiv ℝ c z‖ from
    by simpa using (fderiv ℝ c z).le_opNorm (1,0)).trans cd
  have tv : ‖fderiv ℝ v z (1,0)‖ ≤ J := (show ‖fderiv ℝ v z (1,0)‖ ≤ ‖fderiv ℝ v z‖ from
    by simpa using (fderiv ℝ v z).le_opNorm (1,0)).trans vd
  have sc := slice hc cd
  have sv : ‖velocityJacobian v z‖ ≤ J := slice hv vd
  have divergence : |spatialDivergence v z| ≤ 3*J := by
    apply (divergence_spatial_bound hv).trans
    calc
      _ ≤ ∑ _i : Fin 3, J := Finset.sum_le_sum fun i _ => by
        have hAxis : ‖(axis i : Space)‖ = 1 := by simp [axis,PiLp.norm_single]
        apply ((fderiv ℝ v z).le_opNorm (0,axis i)).trans
        simpa [hAxis] using vd
      _ = _ := by simp
  have mat : |materialDerivative v c z| ≤ J*(1+V) := by
    apply ((fderiv ℝ c z).le_opNorm (1,v z)).trans
    apply mul_le_mul cd _ (norm_nonneg _) jp
    simp only [Prod.norm_def,norm_one]
    exact max_le (by linarith) (speed.trans (by linarith))
  have gamma : |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ (3+(1+V)/d)*J := by
    rw [relativeMassResidual_inv_sound_of_ne_zero (hd.trans_le sound).ne']
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (hd.trans_le sound)]
    calc
      _ ≤ 3*J+(J*(1+V))/d := add_le_add divergence
        ((div_le_div_of_nonneg_left (abs_nonneg _) hd sound).trans
          (div_le_div_of_nonneg_right mat hd.le))
      _ = _ := by ring
  have frac : 0 ≤ (1+V)/d := by positivity
  have one : J ≤ (5+(1+V)/d)*J := by nlinarith only [mul_nonneg frac jp,jp]
  fin_cases i
  · exact tc.trans one
  · exact tv.trans one
  · exact sc.trans one
  · exact sv.trans one
  · exact gamma.trans (mul_le_mul_of_nonneg_right (by linarith) jp)
  · change 2*‖velocityJacobian v z‖+|relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ _
    linarith only [sv,gamma]

end ChaplyginBlowup.Seed
