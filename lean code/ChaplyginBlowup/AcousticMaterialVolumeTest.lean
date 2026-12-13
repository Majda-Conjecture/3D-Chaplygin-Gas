import ChaplyginBlowup.AcousticMaterialTimeTesting
import ChaplyginBlowup.AcousticJacobiRegularTimeL2
import ChaplyginBlowup.LagrangianChangeOfVariables

/-! The slice material balance tested in physical time and space. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

open TimeSobolev Acoustic

local notation "L²" => SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

private theorem physical_complex_slices_inner_eq {T : ℝ}
    {r f : SpaceTime → ℂ} (hr : MemLp r 2 (slabVolume T)) (hf : MemLp f 2 (slabVolume T))
    {U V : TimeL2 T L²}
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => r (t,x)) =ᵐ[volume] U t)
    (hV : ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume] V t) :
    ⟪U,V⟫ = ∫ y, ⟪r y,f y⟫ ∂slabVolume T := by
  have hI : Integrable (fun y => ⟪r y,f y⟫) (slabVolume T) :=
    (L2.integrable_inner (𝕜 := ℝ) (hr.toLp r) (hf.toLp f)).congr
      ((hr.coeFn_toLp.and hf.coeFn_toLp).mono fun _ h => congrArg₂ (inner ℝ) h.1 h.2)
  rw [slabVolume_eq_prod] at hI
  rw [slabVolume_eq_prod,integral_prod _ hI,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU,hV] with t ht hs
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht,hs] with x htx hsx
  exact (congrArg₂ (fun a b : ℂ => ⟪a,b⟫) htx hsx).symm

private theorem exists_timeCoefficientSlice {T : ℝ} (a : ℝ → Space → ℂ)
    (ha : MemLp (Function.uncurry a) ⊤ (slabVolume T))
    (hSlice : ∀ t, MemLp (a t) ⊤ (volume : Measure Space))
    (U : TimeL2 T L²) :
    ∃ V : TimeL2 T L², ∀ᵐ t ∂timeMeasure T, V t = scalarCoefficientL2 (hSlice t) (U t) := by
  rw [slabVolume_eq_prod] at ha
  have h := memLp_scalarCoefficientL2_onSlab a ha hSlice (Lp.memLp U)
  exact ⟨h.toLp _,h.coeFn_toLp⟩

set_option maxHeartbeats 21500000 in
theorem materialTime_volumeAdjoint {T : ℝ} (hT : 0 < T)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 1 (v t j))
    (hv₀ : ∀ j, MemLp (fun y : SpaceTime => v y.1 j y.2) ⊤ (slabVolume T))
    (hv₁ : ∀ j, MemLp (fun y : SpaceTime => partialCoeff (axis j) (v y.1 j) y.2) ⊤ (slabVolume T))
    (U : H1 (E := L²) T) (Q : TimeL2 T L²)
    (hQ : ∀ᵐ t ∂timeMeasure T, D (Q t) = D ((U : Graph T L²).snd t)+
      advectionDist (v t) (D ((U : Graph T L²).fst t)))
    {r s : SpaceTime → ℂ} (hr : MemLp r 2 (slabVolume T)) (hs : MemLp s 2 (slabVolume T))
    (hUr : ∀ᵐ t ∂timeMeasure T, (fun x => r (t,x)) =ᵐ[volume] (U : Graph T L²).fst t)
    (hQs : ∀ᵐ t ∂timeMeasure T, (fun x => s (t,x)) =ᵐ[volume] Q t)
    {ψ : SpaceTime → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ)
    (hS : tsupport ψ ⊆ Prod.fst ⁻¹' Ioo 0 T) :
    (∫ y, ⟪s y,ψ y⟫ ∂slabVolume T)+
      (∑ j : Fin 3, ((∫ y, ⟪v y.1 j y.2*r y,directional (0,axis j) ψ y⟫ ∂slabVolume T)+
        (∫ y, ⟪partialCoeff (axis j) (v y.1 j) y.2*r y,ψ y⟫ ∂slabVolume T)))+
      (∫ y, ⟪r y,directional (1,0) ψ y⟫ ∂slabVolume T) = 0 := by
  let τ := timeMeasure T
  let ν := slabVolume T
  let u := (U : Graph T L²).fst
  have hA₀ (j : Fin 3) : ∃ V₀ : TimeL2 T L², ∀ᵐ t ∂τ,
      V₀ t = scalarCoefficientL2 (hv t j [] (by decide)).2 (u t) :=
    exists_timeCoefficientSlice (fun t => v t j) (hv₀ j) (fun t => (hv t j [] (by decide)).2) u
  have hA₁ (j : Fin 3) : ∃ V₁ : TimeL2 T L², ∀ᵐ t ∂τ,
      V₁ t = scalarCoefficientL2 (hv t j [j] (by simp)).2 (u t) :=
    exists_timeCoefficientSlice (fun t => partialCoeff (axis j) (v t j)) (hv₁ j)
      (fun t => (hv t j [j] (by simp)).2) u
  choose V₀ hV₀ using hA₀
  choose V₁ hV₁ using hA₁
  obtain ⟨W,V,φ,hW₀,hWT,hVal,hDer,hψW,hψdW,hψdV⟩ := exists_materialCompactTestingPaths hT hψ hK hS
  have hϕ : MemLp ψ 2 ν := (hψ.continuous.memLp_of_hasCompactSupport hK).mono_measure Measure.restrict_le_self
  have hϕd (d : SpaceTime) : MemLp (directional d ψ) 2 ν := by
    have hC : Continuous (directional d ψ) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hKd : HasCompactSupport (directional d ψ) :=
      hK.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ d)
    exact (hC.memLp_of_hasCompactSupport hKd).mono_measure Measure.restrict_le_self
  have hProduct {a : ℝ → Space → ℂ} (V' : TimeL2 T L²)
      (ha : ∀ t, MemLp (a t) ⊤ (volume : Measure Space))
      (hV' : ∀ᵐ t ∂τ, V' t = scalarCoefficientL2 (ha t) (u t)) :
      ∀ᵐ t ∂τ, (fun x => a t x*r (t,x)) =ᵐ[volume] V' t := by
    filter_upwards [hV',hUr] with t ht hrep
    rw [ht]
    filter_upwards [hrep,scalarCoefficientL2_ae (ha t) (u t)] with x hx hx'
    rw [hx,hx']
  have hF₀ (j : Fin 3) :=
    physical_complex_slices_inner_eq (hr.mul' (hv₀ j)) (hϕd (0,axis j))
      (hProduct (V₀ j) (fun t => (hv t j [] (by decide)).2) (hV₀ j)) (hψdV j)
  have hF₁ (j : Fin 3) :=
    physical_complex_slices_inner_eq (hr.mul' (hv₁ j)) hϕ
      (hProduct (V₁ j) (fun t => (hv t j [j] (by simp)).2) (hV₁ j)) hψW
  have hJ := materialTime_l2_adjointPairing hT v hv U Q V₀ V₁ hV₀ hV₁ hQ W hW₀ hWT φ V hVal hDer
  rw [physical_complex_slices_inner_eq hs hϕ hQs hψW,
    physical_complex_slices_inner_eq hr (hϕd (1,0)) hUr hψdW] at hJ
  simpa only [hF₀,hF₁] using hJ


set_option maxHeartbeats 8300000 in
theorem materialTime_volumeAdjoint_realTest {T : ℝ} (hT : 0 < T)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 1 (v t j))
    (hv₀ : ∀ j, MemLp (fun y : SpaceTime => v y.1 j y.2) ⊤ (slabVolume T))
    (hv₁ : ∀ j, MemLp (fun y : SpaceTime => partialCoeff (axis j) (v y.1 j) y.2) ⊤ (slabVolume T))
    (U : H1 (E := L²) T) (Q : TimeL2 T L²)
    (hQ : ∀ᵐ t ∂timeMeasure T, D (Q t) = D ((U : Graph T L²).snd t)+
      advectionDist (v t) (D ((U : Graph T L²).fst t)))
    {r s : SpaceTime → ℂ} (hr : MemLp r 2 (slabVolume T)) (hs : MemLp s 2 (slabVolume T))
    (hUr : ∀ᵐ t ∂timeMeasure T, (fun x => r (t,x)) =ᵐ[volume] (U : Graph T L²).fst t)
    (hQs : ∀ᵐ t ∂timeMeasure T, (fun x => s (t,x)) =ᵐ[volume] Q t)
    {φ : SpaceTime → ℝ} (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ Prod.fst ⁻¹' Ioo 0 T) :
    (∫ y, (s y).re*φ y ∂slabVolume T)+
      (∑ j : Fin 3, ((∫ y, (v y.1 j y.2*r y).re*directional (0,axis j) φ y ∂slabVolume T)+
        (∫ y, (partialCoeff (axis j) (v y.1 j) y.2*r y).re*φ y ∂slabVolume T)))+
      (∫ y, (r y).re*directional (1,0) φ y ∂slabVolume T) = 0 := by
  let C := Complex.ofRealCLM
  let ψ := C ∘ φ
  have hψ : ContDiff ℝ ∞ ψ := C.contDiff.comp hφ
  have hP : tsupport ψ ⊆ tsupport φ := by
    apply closure_mono
    intro y hy h
    exact hy (show C (φ y) = 0 by rw [h,map_zero])
  have hKs := hK.of_isClosed_subset (isClosed_tsupport ψ) hP
  have hDer (d y : SpaceTime) : directional d ψ y = Complex.ofReal (directional d φ y) := by
    have h := C.hasFDerivAt.comp y (hφ.differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ (C ∘ φ) y d = _
    rw [h.fderiv]
    rfl
  have hInner (a : ℂ) (b : ℝ) : ⟪a,(b:ℂ)⟫ = a.re*b := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    change ((b:ℂ)*star a).re = _
    simp [Complex.mul_re,mul_comm]
  have h := materialTime_volumeAdjoint hT v hv hv₀ hv₁ U Q hQ hr hs hUr hQs hψ hKs (hP.trans hS)
  have hψEq (z : SpaceTime) : ψ z = (φ z : ℂ) := rfl
  simpa only [hDer,hψEq,hInner] using h

end ChaplyginBlowup.Sobolev
