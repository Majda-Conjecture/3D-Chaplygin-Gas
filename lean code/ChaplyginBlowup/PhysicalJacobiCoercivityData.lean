import ChaplyginBlowup.JacobiOrdinaryExistence
import ChaplyginBlowup.SlabPointwiseAlgebra
import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! In the fixed-coordinate argument the two endpoint Poincaré constant
is determined by the time integral of the spatial supremum of γ.
Here the multiplier and the signed curvature bound are obtained on the
same label space as the given Jacobi displacement. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff RealInnerProductSpace BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Variational

private theorem spatial_lpNorm_top_eq_boundedContinuousNorm (f : Space →ᵇ ℝ) :
    lpNorm (f : Space → ℝ) ⊤ volume = ‖f‖ := by
  have hb : ∀ᵐ x ∂(volume : Measure Space), ‖f x‖ ≤ ‖f‖ := Eventually.of_forall f.norm_coe_le_norm
  have hm := memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖ hb
  have he : eLpNorm (f : Space → ℝ) ⊤ volume ≤ ENNReal.ofReal ‖f‖ := eLpNormEssSup_le_of_ae_bound hb
  refine le_antisymm ?_ ?_
  · simpa only [toReal_eLpNorm hm.1,ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  · let S := lpNorm (f : Space → ℝ) ⊤ volume
    apply (BoundedContinuousFunction.norm_le lpNorm_nonneg).2
    have hAe : (fun x => max ‖f x‖ S) =ᵐ[(volume : Measure Space)] fun _ => S :=
      (ae_le_lpNorm_exponent_top hm).mono fun _ hx => max_eq_right hx
    have hAll := Measure.eq_of_ae_eq hAe (f.continuous.norm.max continuous_const) continuous_const
    exact fun x => (le_max_left _ _).trans (congrFun hAll x).le

set_option maxHeartbeats 2500000 in
theorem OrdinaryJacobiSolution.physical_mass_Poincare {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space}
    {ρ β : SpaceTime → ℝ} {G : MassSlabL2 T ρ} (J : OrdinaryJacobiSolution X v ρ β G)
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρp : ∀ z ∈ U, 0 < ρ z) (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O) (hStart : ∀ x, X (0,x) = x)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O) {d : ℝ} (hd : 0 < d) (h₀ : ∀ x, d ≤ ρ (0,x))
    (hγ : HasContinuousBoundedSpatialDerivativesTo 0 (fun (t : Icc (0:ℝ) T) x => relativeMassResidual ρ v (t,x))) :
    let B (t : ℝ) := lpNorm (fun x => relativeMassResidual ρ v (t,x)) ⊤ (volume : Measure Space)
    let r := T/Real.pi*Real.exp ((∫ t, B t ∂timeMeasure T)/2)
    ∀ z : Graph T SpatialL2, z ∈ H10 T → ‖J.massScaling z.fst‖ ≤ r*‖J.massScaling z.snd‖ := by
  intro B r
  let I := Icc (0:ℝ) T
  obtain ⟨Γ,hΓ,hRep⟩ := hγ [] (by simp)
  have rep (t : I) : (Γ t : Space → ℝ) = fun x => relativeMassResidual ρ v (t,x) := funext (hRep t)
  have normAt (t : I) : B t = ‖Γ t‖ := by
    dsimp only [B]
    rw [← rep t]
    exact spatial_lpNorm_top_eq_boundedContinuousNorm _
  have hΓNorm : Continuous (fun t => ‖Γ t‖) := by
    simpa only [dist_zero_right] using hΓ.dist (continuous_const : Continuous (fun _ : I => (0 : Space →ᵇ ℝ)))
  have hB : ContinuousOn B I := continuousOn_iff_continuous_restrict.mpr
    (hΓNorm.congr fun t => (normAt t).symm)
  have hMajor (t : ℝ) (ht : t ∈ I) (a : Space) : |relativeMassResidual ρ v (flowLift X (t,a))| ≤ B t := by
    let i : I := ⟨t,ht⟩
    have h := (Γ i).norm_coe_le_norm (X (t,a))
    rw [← normAt i] at h
    change |relativeMassResidual ρ v (t,X (t,a))| ≤ B t
    simpa only [rep i,Real.norm_eq_abs] using h
  let Bc : C(I,ℝ) := ⟨fun t => ‖Γ t‖,hΓNorm⟩
  have uniform (t : ℝ) (ht : t ∈ I) (a : Space) :
      |relativeMassResidual ρ v (flowLift X (t,a))| ≤ ‖Bc‖ :=
    (hMajor t ht a).trans ((normAt ⟨t,ht⟩).le.trans
      (by simpa only [Bc,ContinuousMap.coe_mk,Real.norm_of_nonneg (norm_nonneg _)] using Bc.norm_coe_le_norm ⟨t,ht⟩))
  obtain ⟨M,hM,hP⟩ := exists_lagrangianMass_poincare_of_flow hT hO hU hX hv hρ hρp hMap hFlow hStart
    hSlab hd h₀ (hB.intervalIntegrable_of_Icc hT.le) hMajor (norm_nonneg Bc) uniform
  have hAct : ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ) := fun u =>
    by simpa only [massNormalisationCoefficient,smul_apply,one_apply_eq_self] using hM u
  have hEq := slabCoefficient_unique hAct J.massScaling_rep
  intro z hz
  simpa only [hEq,intervalIntegral.integral_of_le hT.le,r,timeMeasure] using hP z hz

theorem physicalJacobi_label_coercivity {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space}
    {ρ β : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O) (hXm : Measurable X)
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U) (hρm : Measurable ρ) (hρp : ∀ z ∈ U, 0 < ρ z)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hStart : ∀ x, X (0,x) = x) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hUslab : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hBij : ∀ t ∈ Ioo 0 T, Function.Bijective (fun a => X (t,a)))
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    {r κ k K₀ b₀ c₀ : ℝ} (hr : 0 ≤ r) (hK₀ : 0 ≤ K₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 ≤ c₀)
    (hβ : AEStronglyMeasurable β (slabVolume T))
    (hK : ∀ᵐ y ∂slabVolume T, ‖jacobiCurvature ρ v y‖ ≤ K₀) (hb : ∀ᵐ y ∂slabVolume T, |β y| ≤ b₀)
    (hc : ∀ᵐ y ∂slabVolume T, ‖β y • velocityJacobian v y‖ ≤ c₀)
    (hk : ∀ᵐ y ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v y q,q⟫ ≤ k*‖q‖^2)
    (hκ : κ ≤ 1-k*r^2-b₀*r-c₀*r^2) :
    ∃ K B : SlabEndomorphism T, ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) ∧
      (∀ p : TimeL2 T SpatialL2, ⟪K p,p⟫ ≤ k*‖p‖^2) ∧
      ActsAsSlabCoefficient B (fun z => β (flowLift X z) • 1) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), ‖β (flowLift X (t,x)) • velocityJacobian v (flowLift X (t,x))‖ ≤ c₀) ∧
      κ ≤ 1-k*r^2-‖B‖*r-c₀*r^2 := by
  let S := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hOs : S ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hDet (z : SpaceTime) (hz : z ∈ S) :
      0 ≤ (Piola.jacobian (fun b => X (z.1,b)) z.2).det :=
    (flowDeterminant_pos hO hU hX hv hMap hFlow hStart (a := z.2)
      (fun t ht => hSlab ⟨ht,mem_univ _⟩) (Ioo_subset_Icc_self hz.1)).le
  have hPres := measurePreserving_flowLift_mass hO hX hXm hOs hBij hDet hρm (fun y hy => (hρp y (hUslab hy)).le)
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn hO hX hρ.continuousOn hMap).mono hOs).aemeasurable hSm
  have hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z := (ae_restrict_mem hSm).mono fun z hz => hw z (hOs hz)
  have hXq := quasiMeasurePreserving_flowLift_volume hPres hwm hwp
  obtain ⟨K,B,_,hBn,_,hQuad,hOp⟩ := exists_jacobiSlabOperators hK₀ hb₀ hc₀ hU hUslab hXq hv hρ
    (fun z hz => (hρp z hz).ne') hβ hK hb hc hk
  refine ⟨K,B,fun u => (hOp u).mono fun _ ht => ht.mono fun _ hx => hx.1,hQuad,?_,?_,?_⟩
  · intro u
    filter_upwards [hOp u] with t ht
    filter_upwards [ht] with x hx
    simpa only [smul_apply,one_apply_eq_self] using hx.2.1
  · have hPull := hXq.ae hc
    rw [slabVolume_eq_prod] at hPull
    exact Measure.ae_ae_of_ae_prod hPull
  · exact hκ.trans (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hBn hr)) le_rfl)

end ChaplyginBlowup.Acoustic
