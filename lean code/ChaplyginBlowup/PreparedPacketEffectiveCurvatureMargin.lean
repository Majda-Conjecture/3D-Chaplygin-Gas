import ChaplyginBlowup.PreparedPacketCurvatureMargin
import ChaplyginBlowup.ManuscriptNewtonVelocityIntegral
import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.OuterSeedClosedResidualReadouts

/-! Use the actual closed candidate's enthalpy and residual estimates
to produce its integrated mass and signed effective-curvature reserve. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 17500000 in
theorem preparedPacket_effectiveCurvatureMargin_of_closed_readouts
    {T P η J M E Kparent Kleading Ktail : ℝ} (hT : 0 < T) (hP : 2 ≤ P)
    (hη : 0 < η) (hη₈ : η < 1/8) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hParent : 0 ≤ Kparent) (hLead : 0 ≤ Kleading) (hTail : 0 ≤ Ktail)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0) :
    let I := Icc (0:ℝ) T
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let H := Kparent+Kleading+Ktail
    let K := H+(M*J+E)
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ (t : I) x, |γ (t,x)| ≤ M ∧ ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤ E ∧
      ‖velocityJacobian v (t,x)‖ ≤ J) →
    (∀ (t : I) (x q : Space),
      ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x) q,q⟫ ≤ H*‖q‖^2) →
    Kparent*T^2/Real.pi^2 ≤ 1-4*η → Kleading*T^2/Real.pi^2 ≤ η/2 → Ktail*T^2/Real.pi^2 ≤ η/4 →
    T*M ≤ η → (M*J+E)*T^2/Real.pi^2 ≤ η/4 →
    ∃ Γ : List Space → Trace T (HilbertSpatialL2 ℝ),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) ∧
      (∀ t : I, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) ∧
      0 ≤ K ∧ (∀ (t : I) (x q : Space), ⟪effectiveJacobiCurvature ρ v (t,x) q,q⟫ ≤ K*‖q‖^2) ∧
      ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M ∧ K*T^2/Real.pi^2 ≤ 1-3*η ∧
      2*η ≤ 1-(K*T^2/Real.pi^2)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ∧
      (T/Real.pi)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v/2) ≤ T := by
  intro I ρ γ H K hState hCaps hH hParentPay hLeadPay hTailPay hMassPay hResidualPay
  have hK : 0 ≤ K := by dsimp only [K,H]; positivity
  obtain ⟨Γ,_,hWeak,_,hRep,_⟩ := Seed.exists_closed_seed_residual_readouts hT hP hc hv Pc Pv hState
  obtain ⟨hMeas,hCont⟩ := massResidual_slice_lpNorm_of_finiteTrace c v Γ (hWeak 2) hRep
  let m (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
  have hIntegrable : IntervalIntegrable m volume 0 T := hCont.intervalIntegrable_of_Icc hT.le
  have hm (t : ℝ) (ht : t ∈ I) : m t ≤ M := by
    have hA := (hMeas t ht).1
    have hSup : eLpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal M :=
      eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using (hCaps ⟨t,ht⟩ x).1)
    change lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) ≤ M
    rw [← toReal_eLpNorm hA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSup).trans_eq (ENNReal.toReal_ofReal hM)
  have hMassInt : ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M := by
    change (∫ t in 0..T, m t) ≤ T*M
    exact (intervalIntegral.integral_mono_on hT.le hIntegrable intervalIntegrable_const hm).trans_eq
      (by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul])
  have hSigned (t : I) (x q : Space) : ⟪effectiveJacobiCurvature ρ v (t,x) q,q⟫ ≤ K*‖q‖^2 := by
    let z : SpaceTime := (t,x)
    let A := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z
    let F := γ z • velocityJacobian v z-velocityJacobian (momentumResidual ρ v) z
    obtain ⟨hγ,hE',hJ'⟩ := hCaps t x
    have hγJ : ‖γ z • velocityJacobian v z‖ ≤ M*J := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hγ hJ' (norm_nonneg _) hM
    have hF : ‖F‖ ≤ M*J+E := (norm_sub_le _ _).trans (add_le_add hγJ hE')
    have hSplit : jacobiCurvature ρ v z = A+F := by dsimp only [A,F,γ,jacobiCurvature]; abel
    have hQuad : ⟪F q,q⟫ ≤ (M*J+E)*‖q‖^2 := by
      calc
        _ ≤ |⟪F q,q⟫| := le_abs_self _
        _ ≤ ‖F q‖*‖q‖ := abs_real_inner_le_norm _ _
        _ ≤ ((M*J+E)*‖q‖)*‖q‖ := mul_le_mul_of_nonneg_right (F.le_of_opNorm_le hF q) (norm_nonneg _)
        _ = _ := by ring
    change ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ _
    rw [← jacobiCurvature_quadratic_eq,hSplit,add_apply,inner_add_left]
    exact (add_le_add (hH t x q) hQuad).trans_eq (by dsimp only [K]; ring)
  have hReserve : K*T^2/Real.pi^2 ≤ 1-3*η := by
    calc
      _ = Kparent*T^2/Real.pi^2+Kleading*T^2/Real.pi^2+Ktail*T^2/Real.pi^2+(M*J+E)*T^2/Real.pi^2 := by
        dsimp only [K,H]
        ring
      _ ≤ (1-4*η)+η/2+η/4+η/4 := add_le_add (add_le_add (add_le_add hParentPay hLeadPay) hTailPay) hResidualPay
      _ = _ := by ring
  obtain ⟨hMargin,hPoincare⟩ := preparedPacket_curvature_margin hT.le hη hη₈ hK (hMassInt.trans hMassPay) hReserve
  exact ⟨Γ,hWeak,hRep,hK,hSigned,hMassInt,hReserve,hMargin,hPoincare⟩

end ChaplyginBlowup.Acoustic
