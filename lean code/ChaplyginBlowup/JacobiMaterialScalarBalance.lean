import ChaplyginBlowup.JacobiCorrectedMaterialEquation
import ChaplyginBlowup.UnweightedJacobiMomentum
import ChaplyginBlowup.AcousticMassAdjointTest
import ChaplyginBlowup.AcousticWeakBalanceCongr
import ChaplyginBlowup.NewtonianPoisson
import ChaplyginBlowup.AcousticCoupledStrong
import ChaplyginBlowup.JacobiRadialForcing

/-! Test the mass equation for the same corrected field with the inverse
density times a coordinate test. This supplies the order-zero equation
to differentiate before taking the trace along the flow. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Distributions ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

theorem IsWeakMassMaterialDerivative.volumeAdjoint {T : ℝ} {v : SpaceTime → Space}
    {c : SpaceTime → ℝ} (hc : ContDiffOn ℝ ∞ c (slabInterior T))
    (hcm : Measurable c) (hp : ∀ y ∈ (slabInterior T : Set SpaceTime), 0 < c y)
    {z F : MassSlabL2 T (fun y => (c y)⁻¹)}
    (h : IsWeakMassMaterialDerivative (fun y => (c y)⁻¹) v z F)
    (ψ : 𝓓(slabInterior T, Space)) :
    (∫ y, ⟪z y,transportTest v ψ y⟫ ∂slabVolume T) =
      -∫ y, ⟪F y,ψ y⟫ ∂slabVolume T := by
  let H (y : SpaceTime) := velocityJacobian v y (z y)+F y
  have hCancel (y : SpaceTime) : velocityJacobian v y (z y)+(0:SpaceTime → Space) y-H y = -F y := by
    simp only [Pi.zero_apply,add_zero,H]
    abel
  have hm : IsOrdinaryJacobiMomentum (T := T) v (fun y => (c y)⁻¹) 0 H z 0 := by
    intro φ
    refine (h φ).trans ?_
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    simp only [Pi.zero_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,zero_smul,sub_zero]
    simpa only [Pi.zero_apply,add_zero,inner_neg_left] using
      (congrArg (fun a : Space => ⟪a,φ y⟫) (hCancel y)).symm
  have hw := hm.unweighted_of_inverse_sound hc hcm hp ψ
  simpa only [hCancel,inner_neg_left,integral_neg] using hw

set_option maxHeartbeats 1900000 in
/-- The physical scalar balance used for every spatially differentiated
flow trace. The weak mass derivative already fixes both z and F. -/
theorem IsWeakMassMaterialDerivative.componentBalance {T c₀ : ℝ} {c : SpaceTime → ℝ}
    {v : SpaceTime → Space} (hc : ContDiffOn ℝ ∞ c (slabInterior T))
    (hv : ContDiffOn ℝ ∞ v (slabInterior T)) (hcm : Measurable c)
    (hp : ∀ y ∈ (slabInterior T : Set SpaceTime), 0 < c y)
    (h₀ : 0 < c₀) (hρ : ∀ y ∈ (slabInterior T : Set SpaceTime), c₀ ≤ (c y)⁻¹)
    {z F : MassSlabL2 T (fun y => (c y)⁻¹)}
    (h : IsWeakMassMaterialDerivative (fun y => (c y)⁻¹) v z F) (i : Fin 3) :
    WeakBalanceOn (Ioo 0 T) (fun y => z y i) (fun y => -(z y i) • v y)
      (fun y => F y i+z y i*spatialDivergence v y) := by
  intro φ hφ hK hS
  let O := slabInterior T
  let μ := slabVolume T
  let E : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
  let g := E ∘ φ
  have hSup : tsupport g ⊆ tsupport φ := by
    apply closure_mono
    intro y hy
    contrapose! hy
    exact Function.notMem_support.mpr ((congrArg E (Function.notMem_support.mp hy)).trans E.map_zero)
  let ψ : 𝓓(O,Space) := ⟨g,E.contDiff.comp hφ,hK.of_isClosed_subset (isClosed_tsupport g) hSup,
    fun y hy => ⟨hS (hSup hy),mem_univ y.2⟩⟩
  have hψ (y : SpaceTime) : ψ y = φ y • axis i := rfl
  have hD (y : SpaceTime) : materialDerivative v (ψ : SpaceTime → Space) y =
      materialDerivative v φ y • axis i := by
    change fderiv ℝ (E ∘ φ) y (1,v y) = _
    rw [(E.hasFDerivAt.comp y (hφ.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  let B := balanceTest (fun y => z y i) (fun y => -(z y i) • v y)
    (fun y => F y i+z y i*spatialDivergence v y) φ
  have hB (y : SpaceTime) : B y = ⟪z y,transportTest v ψ y⟫+⟪F y,ψ y⟫ := by
    simp only [B,balanceTest,transportTest,hD,hψ,inner_add_right,smul_smul,real_inner_smul_right,
      real_inner_smul_left,Newtonian.inner_axis,materialDerivative_scalar (hφ.differentiable (by simp) y)]
    ring
  have hCmp := slabVolume_le_massMeasure h₀ ((ae_restrict_mem O.isOpen.measurableSet).mono hρ)
  have hVol (f : MassSlabL2 T (fun y => (c y)⁻¹)) : MemLp (f : SpaceTime → Space) 2 μ :=
    ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).mono_measure hCmp
  have hDiv := spatialDivergence_contDiffOn O.isOpen hv
  have hTwice : ContDiffOn ℝ ∞ (fun y => 2*spatialDivergence v y) O := contDiffOn_const.mul hDiv
  obtain ⟨hReg,hK'⟩ := halfResidualDerivative_test hv hTwice ψ
  have hHalf (y : SpaceTime) : (2*spatialDivergence v y)/2 = spatialDivergence v y := by ring
  simp only [hHalf] at hReg hK'
  have hTr : MemLp (transportTest v ψ) 2 μ :=
    (hReg.continuous.memLp_of_hasCompactSupport hK').mono_measure Measure.restrict_le_self
  have hTest : MemLp (ψ : SpaceTime → Space) 2 μ :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure Measure.restrict_le_self
  have hA := integrable_inner_of_memLp (hVol z) hTr
  have hF := integrable_inner_of_memLp (hVol F) hTest
  have hi : Integrable B μ := (hA.add hF).congr (Eventually.of_forall fun y => (hB y).symm)
  have he : (∫ y, B y ∂μ) = 0 := by
    simp_rw [hB]
    rw [integral_add hA hF,h.volumeAdjoint hc hcm hp ψ,neg_add_cancel]
  apply integral_zero_of_supported_slab (T := T) (f := B) _ ((slabVolume_eq_prod T) ▸ hi)
    ((slabVolume_eq_prod T) ▸ he)
  intro y hy
  have hn : y ∉ tsupport φ := fun hm => hy (Ioo_subset_Ioc_self (hS hm))
  simp [B,balanceTest,timePartial,spatialGradient,image_eq_zero_of_notMem_tsupport hn,
    fderiv_of_notMem_tsupport ℝ hn]

end ChaplyginBlowup.Acoustic
