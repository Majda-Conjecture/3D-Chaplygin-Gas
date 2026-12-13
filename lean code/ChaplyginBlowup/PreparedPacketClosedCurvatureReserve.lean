import ChaplyginBlowup.PreparedPacketClosedPhysicalResidual
import ChaplyginBlowup.PreparedPacketCurvatureMargin
import ChaplyginBlowup.ManuscriptNewtonVelocityIntegral
import ChaplyginBlowup.OuterSeedClosedResidualReadouts

/-! The signed curvature reserve of the general finite packet, on its
actual physical field and using the time integral of its mass residual. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12500000 in
theorem preparedPacket_signed_reserve_of_physical_residual
    {T freq P d η B Cmass Cmom J Kparent Kleading Cremainder : ℝ}
    (hT : 0 < T) (hf : 1 ≤ freq) (hP : 2 ≤ P) (hd : 0 < d)
    (hη : 0 < η) (hη₈ : η < 1/8)
    (hmass : 0 ≤ Cmass) (hmom : 0 ≤ Cmom) (hJ : 0 ≤ J)
    (hKp : 0 ≤ Kparent) (hKl : 0 ≤ Kleading) (hKr : 0 ≤ Cremainder)
    (N : ℕ) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ) (Q : SoundProfile)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (z : SpaceTime) := (c z)⁻¹
    let M := (freq⁻¹)^N*(Cmass/d)
    let E := (freq⁻¹)^N*(freq*(max 1 B*Cmom))
    let H := Kparent+Kleading+Cremainder*(freq⁻¹+(freq⁻¹)^2)
    let K := H+(M*J+E)
    (∀ z ∈ S, d ≤ c z ∧ c z ∈ Icc P⁻¹ P) →
    ContDiffOn ℝ ∞ φ S →
    ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) →
    (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) →
    (∀ (t : I) (y : Space × ℝ),
      ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom) →
    (∀ (t : I) x, ‖velocityJacobian v (t,x)‖ ≤ J) →
    (∀ (t : I) (x q : Space),
      ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x) q,q⟫ ≤ H*‖q‖^2) →
    Kparent*T^2/Real.pi^2 ≤ 1-4*η →
    Kleading*T^2/Real.pi^2 ≤ η/2 →
    (Cremainder*(freq⁻¹+(freq⁻¹)^2))*T^2/Real.pi^2 ≤ η/4 →
    T*M ≤ η → (M*J+E)*T^2/Real.pi^2 ≤ η/4 →
    ∃ Γ : List Space → Trace T (HilbertSpatialL2 ℝ),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) ∧
      (∀ (t : I), (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => relativeMassResidual ρ v (t,x)) ∧
      IntervalIntegrable (fun t => lpNorm (fun x => relativeMassResidual ρ v (t,x)) ⊤
        (volume : Measure Space)) volume 0 T ∧
      0 ≤ K ∧
      (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ K*‖q‖^2) ∧
      ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M ∧
      K*T^2/Real.pi^2 ≤ 1-3*η ∧
      2*η ≤ 1-(K*T^2/Real.pi^2)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ∧
      (T/Real.pi)*Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v/2) ≤ T := by
  intro I S ρ M E H K state hφ hQ residual phaseCap scalarCap momentumCap jacobian hessian
    parentBudget leadingBudget remainderBudget massBudget residualBudget
  have hp := zero_lt_one.trans_le hf
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) _) (div_nonneg hmass hd.le)
  have hK : 0 ≤ K := by
    have hMax : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
    dsimp only [K,H,M,E]
    positivity
  obtain ⟨Γ,_,Γweak,_,Γrep,_⟩ := Seed.exists_closed_seed_residual_readouts hT hP hc hv Pc Pv
    (fun t x => (state (t,x) ⟨t.property,mem_univ x⟩).2)
  have caps := preparedPacket_physical_residual_caps hf hd hmass hmom N v c φ Q
    (hc.of_le (by norm_num)) (fun z hz => (state z hz).1) hφ hQ residual
    phaseCap scalarCap momentumCap
  obtain ⟨γMem,γCont⟩ := massResidual_slice_lpNorm_of_finiteTrace c v Γ (Γweak 2) Γrep
  let γ := relativeMassResidual ρ v
  let γSize (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
  have γIntegrable : IntervalIntegrable γSize volume 0 T :=
    γCont.intervalIntegrable_of_Icc hT.le
  have size (t : ℝ) (ht : t ∈ I) : γSize t ≤ M := by
    have hA := (γMem t ht).1
    have hSup : eLpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal M :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using (caps ⟨t,ht⟩ x).1)
    change lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) ≤ M
    rw [← toReal_eLpNorm hA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSup).trans_eq (ENNReal.toReal_ofReal hM)
  have massBound : ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*M := by
    change (∫ t in 0..T, γSize t) ≤ T*M
    refine (intervalIntegral.integral_mono_on hT.le γIntegrable intervalIntegrable_const size).trans_eq ?_
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have signed : ∀ᵐ z ∂slabVolume T, ∀ q : Space,
      ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ K*‖q‖^2 := by
    apply ae_slab_of_forall_interior
    intro z hz q
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz.1⟩
    let A := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z
    let R := γ z • velocityJacobian v z-velocityJacobian (momentumResidual ρ v) z
    have hΓJ : ‖γ z • velocityJacobian v z‖ ≤ M*J := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (caps t z.2).1 (jacobian t z.2) (norm_nonneg _) hM
    have hR : ‖R‖ ≤ M*J+E := (norm_sub_le _ _).trans (add_le_add hΓJ (caps t z.2).2)
    have hSplit : jacobiCurvature ρ v z = A+R := by
      unfold A R γ jacobiCurvature
      abel
    have hTail : ⟪R q,q⟫_ℝ ≤ (M*J+E)*‖q‖^2 := calc
      _ ≤ |⟪R q,q⟫_ℝ| := le_abs_self _
      _ ≤ ‖R q‖*‖q‖ := abs_real_inner_le_norm _ _
      _ ≤ ((M*J+E)*‖q‖)*‖q‖ := mul_le_mul_of_nonneg_right (R.le_of_opNorm_le hR q) (norm_nonneg _)
      _ = _ := by ring
    rw [← jacobiCurvature_quadratic_eq,hSplit,add_apply,inner_add_left]
    exact (add_le_add (hessian t z.2 q) hTail).trans_eq (by dsimp only [K]; ring)
  have normalized : K*T^2/Real.pi^2 ≤ 1-3*η := calc
    _ = Kparent*T^2/Real.pi^2+Kleading*T^2/Real.pi^2+
        (Cremainder*(freq⁻¹+(freq⁻¹)^2))*T^2/Real.pi^2+(M*J+E)*T^2/Real.pi^2 := by
      dsimp only [K,H]
      ring
    _ ≤ (1-4*η)+η/2+η/4+η/4 :=
      add_le_add (add_le_add (add_le_add parentBudget leadingBudget) remainderBudget) residualBudget
    _ = _ := by ring
  obtain ⟨margin,poincare⟩ := preparedPacket_curvature_margin hT.le hη hη₈ hK
    (massBound.trans massBudget) normalized
  exact ⟨Γ,Γweak,Γrep,γIntegrable,hK,signed,massBound,normalized,margin,poincare⟩

end ChaplyginBlowup.Acoustic
