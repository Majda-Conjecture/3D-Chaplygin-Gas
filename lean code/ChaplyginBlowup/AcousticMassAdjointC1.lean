import ChaplyginBlowup.JacobiRadialForcing
import ChaplyginBlowup.JacobiMaterialC1Test
import ChaplyginBlowup.NormalisedMaterialGraphC1

/-! First-order compact physical tests are sufficient for the original
change to density and the half-residual used in the time trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

private theorem integral_slabMass_inner {T : ℝ} {ρ : SpaceTime → ℝ}
    (hρ : AEMeasurable ρ (slabVolume T))
    (hPos : ∀ᵐ y ∂slabVolume T, 0 ≤ ρ y) (f g : SpaceTime → Space) :
    (∫ y, ⟪f y,g y⟫ ∂slabMassMeasure T ρ) =
      ∫ y, ⟪f y,ρ y • g y⟫ ∂slabVolume T := by
  rw [slabMassMeasure,integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hρ)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hPos] with y hy
  rw [Function.comp_apply,ENNReal.toReal_ofReal hy,real_inner_smul_right,smul_eq_mul]

set_option maxHeartbeats 11000000 in
theorem weak_materialEquation_halfResidual_of_volumeAdjoint_contDiffOne {T m C : ℝ}
    {v r D : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hv : ContinuousOn v (slabInterior T))
    (hDiv : ContinuousOn (spatialDivergence v) (slabInterior T))
    (hγ : ContinuousOn γ (slabInterior T))
    (hγb : MemLp γ ⊤ (slabMassMeasure T ρ))
    (hρ : ContDiffOn ℝ 1 ρ (slabInterior T)) (hm : 0 < m)
    (hρbd : ∀ y ∈ (slabInterior T : Set SpaceTime), m ≤ ρ y ∧ ρ y ≤ C)
    (hMass : EqOn (materialDerivative v ρ)
      (fun y => (γ y-spatialDivergence v y)*ρ y) (slabInterior T))
    (hr : MemLp r 2 (slabMassMeasure T ρ)) (hD : MemLp D 2 (slabMassMeasure T ρ))
    (hWeak : ∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r y,materialDerivative v (φ : SpaceTime → Space) y+
          spatialDivergence v y • φ y⟫ ∂slabVolume T)+
        (∫ y, ⟪D y,φ y⟫ ∂slabVolume T) = 0)
    {ψ : SpaceTime → Space} (hψ : ContDiff ℝ 1 ψ) (hψK : HasCompactSupport ψ)
    (hψS : tsupport ψ ⊆ slabInterior T) :
    (∫ y, ⟪r y,materialDerivative v ψ y+(γ y/2) • ψ y⟫ ∂slabMassMeasure T ρ)+
      (∫ y, ⟪D y+(γ y/2) • r y,ψ y⟫ ∂slabMassMeasure T ρ) = 0 := by
  let O := slabInterior T
  let φ (y : SpaceTime) := ρ y • ψ y
  have hS : tsupport φ ⊆ tsupport ψ := tsupport_smul_subset_right ρ ψ
  have hCφ : ContDiff ℝ 1 φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (O : Set SpaceTime)
    · exact (hρ.smul hψ.contDiffOn).contDiffAt (O.isOpen.mem_nhds hy)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hψS (hS h))))
  have hin : ∀ᵐ y ∂slabVolume T, y ∈ (O : Set SpaceTime) := ae_restrict_mem O.isOpen.measurableSet
  have hCmp := slabVolume_le_massMeasure hm (hin.mono fun y hy => (hρbd y hy).1)
  have hrv := (hr.smul_measure ENNReal.ofReal_ne_top).mono_measure hCmp
  have hDv := (hD.smul_measure ENNReal.ofReal_ne_top).mono_measure hCmp
  have hLoc (K : Set SpaceTime) (hK : IsCompact K) : slabVolume T K < ⊤ := by
    letI : IsFiniteMeasureOnCompacts (slabVolume T) := by unfold slabVolume; infer_instance
    exact hK.measure_lt_top
  have hw := materialAdjoint_test_contDiffOne hrv hDv
    (fun f => eq_neg_of_add_eq_zero_left (hWeak f)) hv hDiv hLoc hCφ
    (hψK.of_isClosed_subset (isClosed_tsupport _) hS) (hS.trans hψS)
  have hPos (y : SpaceTime) (hy : y ∈ (O : Set SpaceTime)) : 0 ≤ ρ y :=
    hm.le.trans (hρbd y hy).1
  have hEq (y : SpaceTime) (hy : y ∈ (O : Set SpaceTime)) :
      materialDerivative v φ y+spatialDivergence v y • φ y =
        ρ y • ((materialDerivative v ψ y+(γ y/2) • ψ y)+(γ y/2) • ψ y) := by
    have hρd := (hρ.contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have hψd := hψ.differentiable one_ne_zero y
    have hd : materialDerivative v φ y =
        ρ y • materialDerivative v ψ y+materialDerivative v ρ y • ψ y := by
      change fderiv ℝ (fun z : SpaceTime => ρ z • ψ z) y (1,v y) = _
      rw [fderiv_fun_smul hρd hψd,add_apply,smul_apply,
        ContinuousLinearMap.smulRight_apply]
      rfl
    change materialDerivative v φ y+spatialDivergence v y • (ρ y • ψ y) = _
    have hCoeff : (γ y-spatialDivergence v y)*ρ y+spatialDivergence v y*ρ y = ρ y*γ y := by ring
    rw [hd,hMass hy,add_assoc,smul_smul,← add_smul,hCoeff]
    conv_rhs =>
      rw [add_assoc,← add_smul,show γ y/2+γ y/2 = γ y by ring,smul_add,smul_smul]
  have hMem : ∀ᵐ y ∂slabVolume T, y ∈ (O : Set SpaceTime) :=
    ae_restrict_mem O.isOpen.measurableSet
  have hR : AEMeasurable ρ (slabVolume T) :=
    hρ.continuousOn.aemeasurable O.isOpen.measurableSet
  have hP : ∀ᵐ y ∂slabVolume T, 0 ≤ ρ y := hMem.mono hPos
  let μ := slabMassMeasure T ρ
  let ψd (y : SpaceTime) := materialDerivative v ψ y+(γ y/2) • ψ y
  let A (y : SpaceTime) := ⟪r y,ψd y⟫
  let B (y : SpaceTime) := ⟪(γ y/2) • r y,ψ y⟫
  let F (y : SpaceTime) := ⟪D y,ψ y⟫
  have hCbd (y : SpaceTime) (hy : y ∈ (O : Set SpaceTime)) := (hρbd y hy).2
  have hLpψ := memLp_slabMass_of_compactSupport hCbd hψ.continuous hψK
  obtain ⟨hψdc,hψds⟩ := materialTest_contDiffOne_support hv hγ hψ hψS
  have hLpψd := memLp_slabMass_of_compactSupport hCbd hψdc
    (hψK.of_isClosed_subset (isClosed_tsupport _) hψds)
  have hγhalf : MemLp (fun y => γ y/2) ⊤ μ := by
    simpa only [div_eq_mul_inv,mul_comm] using hγb.const_mul ((2:ℝ)⁻¹)
  have hA : Integrable A μ := integrable_inner_of_memLp hr hLpψd
  have hB : Integrable B μ := integrable_inner_of_memLp (hr.smul hγhalf) hLpψ
  have hF : Integrable F μ := integrable_inner_of_memLp hD hLpψ
  have hInner (y : SpaceTime) :
      ⟪r y,ψd y+(γ y/2) • ψ y⟫ = A y+B y := by
    simp only [A,B,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  have hAct : (∫ y, ⟪r y,ψd y+(γ y/2) • ψ y⟫ ∂μ) = -∫ y, F y ∂μ := by
    rw [integral_slabMass_inner hR hP,integral_slabMass_inner hR hP]
    refine (integral_congr_ae ?_).trans hw
    filter_upwards [hMem] with y hy
    apply congrArg (fun z : Space => ⟪r y,z⟫)
    exact (hEq y hy).symm
  simp_rw [hInner] at hAct
  rw [integral_add hA hB] at hAct
  simp_rw [inner_add_left]
  rw [integral_add hF hB]
  change (∫ y, A y ∂μ)+((∫ y, F y ∂μ)+(∫ y, B y ∂μ)) = 0
  linarith only [hAct]

end ChaplyginBlowup.Acoustic
