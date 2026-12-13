import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.JacobiSlabOperators
import ChaplyginBlowup.SlabPointwiseAlgebra

/-! The label-space coercivity of the actual weak form uses only two
joint background derivatives and the original mass change of variables. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem velocityJacobian_continuousOn_of_one {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 1 v O) :
    ContinuousOn (velocityJacobian v) O := by
  have h := (hv.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp
    (continuousOn_const (c := inr ℝ ℝ Space))
  apply h.congr
  rintro ⟨t,x⟩ hz
  exact (((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv

theorem jacobiCurvature_continuousOn_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ : ContDiffOn ℝ 2 ρ O) (hv : ContDiffOn ℝ 2 v O)
    (hρ₀ : ∀ y ∈ O, ρ y ≠ 0) : ContinuousOn (jacobiCurvature ρ v) O := by
  have hA := velocityJacobian_contDiffOn_one_of_two hO hv
  have hh : ContDiffOn ℝ 2 (chaplyginEnthalpy ρ) O :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hGrad := spatialGradient_contDiffOn_one_of_two hO hh
  have hMat : ContDiffOn ℝ 1 (materialDerivative v v) O :=
    (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const.prodMk (hv.of_le (by norm_num)))
  have hE : ContDiffOn ℝ 1 (momentumResidual ρ v) O := hMat.add hGrad
  have hDiv : ContinuousOn (spatialDivergence v) O := by
    change ContinuousOn (fun z => ∑ i : Fin 3, velocityJacobian v z (axis i) i) O
    exact continuousOn_finsetSum _ fun i _ =>
      (EuclideanSpace.proj i).continuous.comp_continuousOn (hA.continuousOn.clm_apply continuousOn_const)
  have hDrho : ContinuousOn (materialDerivative v ρ) O :=
    (hρ.continuousOn_fderiv_of_isOpen hO (by norm_num : 1 ≤ (2 : WithTop ℕ∞))).clm_apply
      (continuousOn_const.prodMk hv.continuousOn)
  have hγ : ContinuousOn (relativeMassResidual ρ v) O :=
    (hDrho.add (hρ.continuousOn.mul hDiv)).div hρ.continuousOn hρ₀
  exact ((velocityJacobian_continuousOn_of_one hO hGrad).add (hγ.smul hA.continuousOn)).sub
    (velocityJacobian_continuousOn_of_one hO hE)

theorem jacobiCurvature_eq_materialDerivative_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ : ContDiffOn ℝ 2 ρ O) (hv : ContDiffOn ℝ 2 v O)
    (hρ₀ : ∀ y ∈ O, ρ y ≠ 0) {z : SpaceTime} (hz : z ∈ O) :
    jacobiCurvature ρ v z = relativeMassResidual ρ v z • velocityJacobian v z -
      (materialDerivative v (velocityJacobian v) z+velocityJacobian v z*velocityJacobian v z) := by
  have hh : ContDiffOn ℝ 2 (chaplyginEnthalpy ρ) O :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hg := spatialGradient_contDiffOn_one_of_two hO hh
  have hMat : ContDiffOn ℝ 1 (materialDerivative v v) O :=
    (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const.prodMk (hv.of_le (by norm_num)))
  have hDiff (F : SpaceTime → Space) (hF : ContDiffOn ℝ 1 F O) :
      DifferentiableAt ℝ (fun x => F (z.1,x)) z.2 :=
    ((hF.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero).comp z.2
      (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  have hE : velocityJacobian (momentumResidual ρ v) z =
      velocityJacobian (materialDerivative v v) z+velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z :=
    fderiv_add (hDiff _ hMat) (hDiff _ hg)
  rw [jacobiCurvature,hE,velocityJacobian_materialDerivative_of_contDiffTwo hO hv hz]
  abel

set_option maxHeartbeats 4900000 in
theorem physicalJacobi_label_coercivity_of_massChange {T : ℝ}
    {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ}
    (hPres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {r κ k K₀ b₀ c₀ : ℝ} (hr : 0 ≤ r) (hK₀ : 0 ≤ K₀) (hb₀ : 0 ≤ b₀)
    (hKm : AEStronglyMeasurable (jacobiCurvature ρ v) (slabVolume T))
    (hβ : AEStronglyMeasurable β (slabVolume T))
    (hK : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ K₀)
    (hb : ∀ᵐ y ∂slabVolume T, |β y| ≤ b₀)
    (hc : ∀ᵐ y ∂slabVolume T, ‖β y • velocityJacobian v y‖ ≤ c₀)
    (hk : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k*‖q‖^2)
    (hκ : κ ≤ 1-k*r^2-b₀*r-c₀*r^2) :
    ∃ K B : SlabEndomorphism T, ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) ∧
      (∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2) ∧
      ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        ‖β (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ c₀) ∧
      κ ≤ 1-k*r^2-‖B‖*r-c₀*r^2 := by
  have hX := quasiMeasurePreserving_flowLift_volume hPres hwm hwp
  let b (z : SpaceTime) := β z • (1 : Space →L[ℝ] Space)
  have hbm : AEStronglyMeasurable b (slabVolume T) := hβ.smul aestronglyMeasurable_const
  have hbNorm : ∀ᵐ z ∂slabVolume T, ‖b z‖ ≤ b₀ := by
    filter_upwards [hb] with y hy
    change ‖β y • (1 : Space →L[ℝ] Space)‖ ≤ b₀
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) norm_id_le).trans hy
  obtain ⟨K,_,hKrep⟩ := exists_pulledSlabOperator hK₀ hX hKm hK
  obtain ⟨B,hBn,hBrep⟩ := exists_pulledSlabOperator hb₀ hX hbm hbNorm
  have hKpoint : ∀ᵐ z ∂slabVolume T, ∀ q : Space,
      ⟪jacobiCurvature ρ v (flowLift X z) q,q⟫ ≤ k*‖q‖^2 :=
    (hX.ae hk).mono fun z hz q => (jacobiCurvature_quadratic_eq ρ v (flowLift X z) q).trans_le (hz q)
  have hC := hX.ae hc
  rw [slabVolume_eq_prod] at hKpoint hC
  have hKquad (u : TimeL2 T SpatialL2) : ⟪K u,u⟫ ≤ k*‖u‖^2 :=
    slabOperator_quadratic_le (μ := (volume : Measure Space))
      (fun t a => jacobiCurvature ρ v (flowLift X (t,a))) K hKrep (Measure.ae_ae_of_ae_prod hKpoint) u
  exact ⟨K,B,hKrep,hKquad,hBrep,Measure.ae_ae_of_ae_prod hC,
    hκ.trans (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hBn hr)) le_rfl)⟩

end ChaplyginBlowup.Acoustic
