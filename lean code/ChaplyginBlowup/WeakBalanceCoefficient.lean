import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticMaterialGradient
import ChaplyginBlowup.AcousticCoupledStrong
import ChaplyginBlowup.AcousticWeakBalanceCongr
import ChaplyginBlowup.AcousticCommutatorPotentials
import ChaplyginBlowup.PhysicalMassProjection

/-! Multiplying a genuine weak balance by a smooth spacetime
coefficient preserves the divergence form, including its exact zeroth
order source. Only the behaviour on the open time slab is used. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 6600000 in
theorem WeakBalanceOn.mul_coefficient {I : Set ℝ} (hI : IsOpen I)
    {u b a : SpaceTime → ℝ} {V : SpaceTime → Space}
    (h : WeakBalanceOn I u V b) (ha : ContDiffOn ℝ ∞ a (I ×ˢ (univ : Set Space))) :
    WeakBalanceOn I (fun z => a z*u z) (fun z => a z • V z)
      (fun z => a z*b z+timePartial a z*u z-⟪spatialGradient a z,V z⟫) := by
  intro φ hφ hK hSupp
  let O := I ×ˢ (univ : Set Space)
  let ψ (z : SpaceTime) := a z*φ z
  have hO : IsOpen O := hI.prod isOpen_univ
  have hOff (z : SpaceTime) (hz : z ∉ O) :
      (φ =ᶠ[𝓝 z] (fun _ => 0)) ∧ (ψ =ᶠ[𝓝 z] (fun _ => 0)) := by
    have hn : z ∉ tsupport φ := fun hφz => hz ⟨hSupp hφz,mem_univ z.2⟩
    have hZero : φ =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
    refine ⟨hZero,hZero.mono fun y hy => ?_⟩
    change φ y = 0 at hy
    change a y*φ y = 0
    rw [hy,mul_zero]
  have hψ : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.mpr (fun z => by
    by_cases hz : z ∈ O
    · exact (ha.contDiffAt (hO.mem_nhds hz)).mul hφ.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff z hz).2)
  have hs : tsupport ψ ⊆ tsupport φ := tsupport_mul_subset_right
  have hTest := h ψ hψ (hK.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hSupp)
  have hEq : balanceTest u V b ψ =
      balanceTest (fun z => a z*u z) (fun z => a z • V z)
        (fun z => a z*b z+timePartial a z*u z-⟪spatialGradient a z,V z⟫) φ := by
    funext z
    by_cases hz : z ∈ O
    · have hα := (ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      have hβ := hφ.differentiable (by simp) z
      have hdψ : DifferentiableAt ℝ ψ z := hα.mul hβ
      have hd : fderiv ℝ ψ z = a z • fderiv ℝ φ z+φ z • fderiv ℝ a z :=
        fderiv_fun_mul hα hβ
      have hTime : timePartial ψ z = a z*timePartial φ z+φ z*timePartial a z := by
        simp only [timePartial,hd,add_apply,smul_apply,smul_eq_mul]
      have hGrad : spatialGradient ψ z = a z • spatialGradient φ z+φ z • spatialGradient a z := by
        apply ext_inner_right ℝ
        intro e
        rw [spatialGradient_inner hdψ,inner_add_left,real_inner_smul_left,real_inner_smul_left,
          spatialGradient_inner hβ,spatialGradient_inner hα,hd]
        simp only [add_apply,smul_apply,smul_eq_mul]
      simp only [balanceTest,hTime,hGrad]
      simp only [inner_add_right,real_inner_smul_right,real_inner_smul_left,ψ]
      rw [real_inner_comm (spatialGradient a z) (V z)]
      ring
    · obtain ⟨hφ₀,hψ₀⟩ := hOff z hz
      have hDφ : fderiv ℝ φ z = 0 :=
        fderiv_of_notMem_tsupport ℝ (notMem_tsupport_iff_eventuallyEq.mpr hφ₀)
      have hDψ : fderiv ℝ ψ z = 0 :=
        fderiv_of_notMem_tsupport ℝ (notMem_tsupport_iff_eventuallyEq.mpr hψ₀)
      have hVφ : φ z = 0 := hφ₀.eq_of_nhds
      have hVψ : ψ z = 0 := hψ₀.eq_of_nhds
      simp only [balanceTest,timePartial,spatialGradient,hDφ,hDψ,hVφ,hVψ,
        zero_apply,map_zero,inner_zero_right,mul_zero,sub_zero,add_zero]
  rwa [hEq] at hTest

/-- The value smoothed by the Bessel gradient in the weighted pressure
identity is the same acoustic density variable multiplied by sound speed. -/
theorem AcousticDriveSolution.soundRatio_weakBalance
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ}
    {v J : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space))) :
    let V (z : SpaceTime) := vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)
    let b (z : SpaceTime) :=
      Y.source.p z+2*(spatialDivergence v z-materialDerivative v c z/c z)*Y.state.p z
    WeakBalanceOn (Ioo 0 T) (fun z => c z*Y.state.p z)
      (fun z => c z • V z)
      (fun z => c z*b z+timePartial c z*Y.state.p z-⟪spatialGradient c z,V z⟫) :=
  Y.mass_equation.mul_coefficient isOpen_Ioo hc

set_option maxHeartbeats 6400000 in
/-- The scalar remainder in the weighted material mass equation. This
expression retains the actual off-shell mass residual and uses the same
velocity and acoustic gradient as the original weak equation. -/
theorem weak_weighted_soundRatio_materialBalance
    {T a R : ℝ} {c p f : SpaceTime → ℝ} {v q u : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hnz : ∀ t ∈ Ioo 0 T, ∀ x, c (t,x) ≠ 0) :
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let b (z : SpaceTime) := ⟪v z,g z⟫_ℝ
    let Z (z : SpaceTime) := c z*p z
    let r (z : SpaceTime) :=
      -(c z)⁻¹*⟪spatialGradient c z,q z⟫-⟪g z,q z⟫-⟪g z,u z⟫+
        (c z)⁻¹*conjugatingWeight a R z.2*f z+(b z+γ z)*Z z
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z))
      (fun z => weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)) →
    WeakBalanceOn (Ioo 0 T) Z (fun z => q z-Z z • v z)
      (fun z => spatialDivergence v z*Z z+r z) := by
  intro γ g b Z r h
  have hz : ∀ᵐ z : SpaceTime ∂((TimeSobolev.timeMeasure T).prod (volume : Measure Space)),
      z ∈ Ioo 0 T ×ˢ (univ : Set Space) :=
    ae_on_time_cylinder measurableSet_Ioo (ae_timeInterior T)
  have hF (z : SpaceTime) (hC : c z ≠ 0) :
      c z • vectorFlux (c z) (v z) (q z) (p z) = q z-Z z • v z := by
    rw [vectorFlux,smul_sub,smul_smul,mul_inv_cancel₀ hC,one_smul,smul_smul]
  apply (h.mul_coefficient isOpen_Ioo hc).congr_slab EventuallyEq.rfl
    (hz.mono fun z hz' => hF z (hnz z.1 hz'.1 z.2))
  filter_upwards [hz] with z hz'
  have hc' : c z ≠ 0 := hnz z.1 hz'.1 z.2
  have hC : DifferentiableAt ℝ c z :=
    (hc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz')).differentiableAt (by simp)
  have hD := materialDerivative_scalar (v := v) hC
  change c z*(weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z))+
      timePartial c z*p z-⟪spatialGradient c z,vectorFlux (c z) (v z) (q z) (p z)⟫ =
    spatialDivergence v z*Z z+r z
  rw [weightedScalarBase,weightedScalarOperator_apply,conjugatingScalarSource,vectorFlux,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  simp only [r,γ,b,g,Z,hD]
  rw [real_inner_comm (spatialGradient c z) (v z)]
  field_simp [hc'] <;> ring

end ChaplyginBlowup.Acoustic
