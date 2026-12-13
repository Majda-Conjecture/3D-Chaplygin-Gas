import ChaplyginBlowup.JacobiMaterialScalarBalance
import ChaplyginBlowup.AcousticWeakBalanceC1Test

/-! The mass material equation is first tested in a spatial coordinate
against a smooth test. The (C^1) product rule then removes the mass
density from the same physical component. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

set_option maxHeartbeats 11000000 in
theorem IsWeakMassMaterialDerivative.componentBalance_contDiffOne
    {T c₀ : ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (slabInterior T)) (hcm : Measurable c) (h₀ : 0 < c₀)
    (hPos : ∀ y ∈ (slabInterior T : Set SpaceTime), 0 < c y)
    (hLo : ∀ y ∈ (slabInterior T : Set SpaceTime), c₀ ≤ (c y)⁻¹)
    {z F : MassSlabL2 T (fun y => (c y)⁻¹)}
    (h : IsWeakMassMaterialDerivative (fun y => (c y)⁻¹) v z F) (i : Fin 3) :
    let μ := slabVolume T
    let ρ (w : SpaceTime) := (c w)⁻¹
    let γ := relativeMassResidual ρ v
    MemLp ρ ⊤ μ → MemLp v ⊤ μ → MemLp γ ⊤ μ →
    WeakBalanceOn (Ioo 0 T) (fun w => z w i) (fun w => -(z w i) • v w)
      (fun w => F w i+z w i*spatialDivergence v w) := by
  intro μ ρ γ hρ hv hγ
  let O := slabInterior T
  let U (w : SpaceTime) := ρ w*z w i
  let A (w : SpaceTime) := -U w • v w
  let L (w : SpaceTime) := ρ w*F w i
  let B (w : SpaceTime) := L w+γ w*U w
  have hO : IsOpen (O : Set SpaceTime) := O.isOpen
  have hInside : ∀ᵐ w ∂μ, w ∈ O := ae_restrict_mem hO.measurableSet
  have hCmp := slabVolume_le_massMeasure h₀ (hInside.mono hLo)
  have hVol (f : MassSlabL2 T ρ) : MemLp (f : SpaceTime → Space) 2 μ :=
    ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).mono_measure hCmp
  let X := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hz : MemLp (fun w => z w i) 2 μ := X.lipschitz.comp_memLp X.map_zero (hVol z)
  have hF : MemLp (fun w => F w i) 2 μ := X.lipschitz.comp_memLp X.map_zero (hVol F)
  have hU : MemLp U 2 μ := hz.mul' hρ
  have hA : MemLp A 2 μ := hv.smul hU.neg
  have hL : MemLp L 2 μ := hF.mul' hρ
  have hB : MemLp B 2 μ := hL.add (hU.mul' hγ)
  have hWeighted : WeakBalanceOn (Ioo 0 T) U A B := by
    intro φ hφ hK hS
    let E := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
    let ψ₀ := E ∘ φ
    have hSup : tsupport ψ₀ ⊆ tsupport φ := by
      apply closure_mono
      intro w hw
      contrapose! hw
      exact Function.notMem_support.mpr ((congrArg E (Function.notMem_support.mp hw)).trans E.map_zero)
    let ψ : 𝓓(O,Space) := ⟨ψ₀,E.contDiff.comp hφ,hK.of_isClosed_subset (isClosed_tsupport _) hSup,
      fun w hw => ⟨hS (hSup hw),mem_univ w.2⟩⟩
    have hψ (w : SpaceTime) : ψ w = φ w • axis i := rfl
    have hD (w : SpaceTime) : materialDerivative v (ψ : SpaceTime → Space) w =
        materialDerivative v φ w • axis i := by
      change fderiv ℝ (E ∘ φ) w (1,v w) = _
      rw [(E.hasFDerivAt.comp w (hφ.differentiable (by simp) w).hasFDerivAt).fderiv]
      rfl
    let C (w : SpaceTime) := ρ w*⟪z w,materialDerivative v (ψ : SpaceTime → Space) w+γ w • ψ w⟫
    have hDensity : AEMeasurable (ENNReal.ofReal ∘ ρ) μ :=
      (ENNReal.measurable_ofReal.comp hcm.inv).aemeasurable
    have hFinite : ∀ᵐ w ∂μ, (ENNReal.ofReal ∘ ρ) w < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hEq := h ψ
    change (∫ w, ⟪z w,materialDerivative v (ψ : SpaceTime → Space) w+γ w • ψ w⟫
      ∂(μ.withDensity (ENNReal.ofReal ∘ ρ))) =
      -∫ w, ⟪F w,ψ w⟫ ∂(μ.withDensity (ENNReal.ofReal ∘ ρ)) at hEq
    rw [integral_withDensity_eq_integral_toReal_smul₀ hDensity hFinite,
      integral_withDensity_eq_integral_toReal_smul₀ hDensity hFinite] at hEq
    have hLeft : (fun w => ((ENNReal.ofReal ∘ ρ) w).toReal •
        ⟪z w,materialDerivative v (ψ : SpaceTime → Space) w+γ w • ψ w⟫) =ᵐ[μ] C :=
      hInside.mono fun w hw => by
        change (ENNReal.ofReal (ρ w)).toReal * ⟪z w,materialDerivative v (ψ : SpaceTime → Space) w+
          γ w • ψ w⟫ = C w
        rw [ENNReal.toReal_ofReal (show 0 ≤ ρ w from inv_nonneg.mpr (hPos w hw).le)] <;> rfl
    have hRight : (fun w => ((ENNReal.ofReal ∘ ρ) w).toReal • ⟪F w,ψ w⟫) =ᵐ[μ]
        fun w => L w*φ w :=
      hInside.mono fun w hw => by
        change (ENNReal.ofReal (ρ w)).toReal • ⟪F w,ψ w⟫ = L w*φ w
        rw [ENNReal.toReal_ofReal (show 0 ≤ ρ w from inv_nonneg.mpr (hPos w hw).le),hψ]
        simp only [L,smul_eq_mul,real_inner_smul_right,Newtonian.inner_axis]
        ring
    rw [integral_congr_ae hLeft,integral_congr_ae hRight] at hEq
    have hE (w : SpaceTime) : balanceTest U A B φ w = C w+L w*φ w := by
      simp only [balanceTest,A,B,U,C,hD,hψ,inner_add_right,smul_smul,real_inner_smul_right,
        real_inner_smul_left,Newtonian.inner_axis,materialDerivative_scalar (hφ.differentiable (by simp) w)]
      ring
    have hψLp : MemLp φ 2 μ :=
      (hφ.continuous.memLp_of_hasCompactSupport hK).mono_measure Measure.restrict_le_self
    have hTime : MemLp (timePartial φ) 2 μ :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hK.fderiv_apply ℝ (1,0))).mono_measure Measure.restrict_le_self
    have hGradK : HasCompactSupport (spatialGradient φ) := by
      apply hK.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport _)
      intro w hw
      by_contra hn
      exact hw (by simp only [spatialGradient,fderiv_of_notMem_tsupport ℝ hn,map_zero])
    have hGrad : MemLp (spatialGradient φ) 2 μ :=
      ((smooth_spatialGradient hφ).continuous.memLp_of_hasCompactSupport hGradK).mono_measure
        Measure.restrict_le_self
    have hI : Integrable (balanceTest U A B φ) μ :=
      ((hU.integrable_mul hTime).sub (integrable_inner_of_memLp hA hGrad)).add (hB.integrable_mul hψLp)
    have hR : Integrable (fun w => L w*φ w) μ := hL.integrable_mul hψLp
    have hC : Integrable C μ := (hI.sub hR).congr (Eventually.of_forall fun w => by
      change balanceTest U A B φ w-L w*φ w = C w
      rw [hE,add_sub_cancel_right])
    have hZero : ∫ w, balanceTest U A B φ w ∂μ = 0 := by
      simp_rw [hE]
      rw [integral_add hC hR,hEq,neg_add_cancel]
    apply integral_zero_of_supported_slab (T := T) _ ((slabVolume_eq_prod T) ▸ hI)
      ((slabVolume_eq_prod T) ▸ hZero)
    intro w hw
    have hn : w ∉ tsupport φ := fun h' => hw (Ioo_subset_Ioc_self (hS h'))
    simp [balanceTest,timePartial,spatialGradient,image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn]
  have hUnweight := hWeighted.mul_coefficient_contDiffOne isOpen_Ioo
    (locallyIntegrableOn_openSlab_of_memLp ((slabVolume_eq_prod T) ▸ hU))
    (locallyIntegrableOn_openSlab_of_memLp ((slabVolume_eq_prod T) ▸ hA))
    (locallyIntegrableOn_openSlab_of_memLp ((slabVolume_eq_prod T) ▸ hB))
    (hc.mono fun w hw => ⟨hw,mem_univ w.2⟩)
  have hZ : ∀ᵐ w ∂μ, c w*U w = z w i := hInside.mono fun w hw => by
    change c w*(ρ w*z w i) = z w i
    rw [← mul_assoc]
    simp only [ρ,mul_inv_cancel₀ (hPos w hw).ne',one_mul]
  have hV : ∀ᵐ w ∂μ, c w • A w = -(z w i) • v w := by
    filter_upwards [hZ] with w hw
    simp only [A,smul_smul,mul_neg,hw]
  have hR : ∀ᵐ w ∂μ, c w*B w+timePartial c w*U w-⟪spatialGradient c w,A w⟫ =
      F w i+z w i*spatialDivergence v w := hInside.mono fun w hw => by
    have hC := (hc.contDiffAt (hO.mem_nhds hw)).differentiableAt one_ne_zero
    dsimp only [B,L,U,A,γ,ρ]
    rw [relativeMassResidual_inv_sound hC (hPos w hw).ne',
      materialDerivative_scalar hC,real_inner_smul_right,real_inner_comm (spatialGradient c w) (v w)]
    field_simp [(hPos w hw).ne']
    ring
  rw [show μ = (timeMeasure T).prod (volume : Measure Space) from slabVolume_eq_prod T] at hZ hV hR
  exact hUnweight.congr_slab hZ hV hR

end ChaplyginBlowup.Acoustic
