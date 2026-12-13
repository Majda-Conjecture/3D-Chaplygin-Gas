import ChaplyginBlowup.AcousticVectorMaterialTest
import ChaplyginBlowup.FiniteAcousticBesselSplits

/-! Convert the conservative slice identity into the weak spacetime
material equation on the same time graph. Only the bounded zero and
first spatial coefficient words enter the testing. -/

noncomputable section

open Set MeasureTheory Filter TemperedDistribution ContinuousLinearMap LineDeriv
open scoped ContDiff Distributions ENNReal SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Sobolev

open TimeSobolev Acoustic

local notation "L²" => SpatialL2
local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

private theorem conservativeAdvection_l2_test (v : Fin 3 → Space → ℂ)
    (hv : BoundedBesselCoefficientWords v) (u : L²) (φ : 𝓢(Space,ℂ)) :
    besselConservativeAdvection hv u φ =
      -(∑ j : Fin 3, ((∫ x, (∂_{axis j} φ) x • (scalarCoefficientL2 (hv j [] (by decide)) u) x ∂volume) +
        ∫ x, φ x • (scalarCoefficientL2 (hv j [j] (by simp)) u) x ∂volume)) := by
  rw [besselConservativeAdvection,sum_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_apply,lineDerivOp_apply_apply,map_neg,Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_apply]
  abel

/-- A slice identity in tempered distributions has the precise weak
material pairing needed for the physical time integration by parts. -/
private theorem conservativeMaterial_l2_test (v : Fin 3 → Space → ℂ)
    (hv : BoundedBesselCoefficientWords v)
    (u du d : SpatialL2) (hd : D d = D du + besselConservativeAdvection hv u)
    (φ : 𝓢(Space,ℂ)) :
    (∫ x, φ x • d x ∂(volume : Measure Space)) +
      (∑ j : Fin 3, ((∫ x, (∂_{axis j} φ) x •
        (scalarCoefficientL2 (hv j [] (by decide)) u) x ∂(volume : Measure Space)) +
        ∫ x, φ x • (scalarCoefficientL2 (hv j [j] (by simp)) u) x ∂(volume : Measure Space))) =
      ∫ x, φ x • du x ∂(volume : Measure Space) := by
  have he := congrArg (fun U : Dist => U φ) hd
  change D d φ = (D du + besselConservativeAdvection hv u) φ at he
  rw [add_apply,conservativeAdvection_l2_test v hv u φ] at he
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply] at he
  rw [he]
  abel

private theorem conservativeMaterial_l2_innerTest (v : Fin 3 → Space → ℂ)
    (hv : BoundedBesselCoefficientWords v)
    (u du d : SpatialL2) (hd : D d = D du + besselConservativeAdvection hv u)
    (φ : 𝓢(Space,ℂ)) :
    ⟪d,φ.toLp 2 volume⟫ +
      (∑ j : Fin 3,
        (⟪scalarCoefficientL2 (hv j [] (by decide)) u,(∂_{axis j} φ).toLp 2 volume⟫ +
          ⟪scalarCoefficientL2 (hv j [j] (by simp)) u,φ.toLp 2 volume⟫)) =
      ⟪du,φ.toLp 2 volume⟫ := by
  have h := congrArg Complex.reCLM (conservativeMaterial_l2_test v hv u du d hd (conjugateSchwartz φ))
  simp only [map_add,map_sum,conjugateSchwartz_lineDeriv,← Lp.toTemperedDistribution_apply,
    schwartz_real_pairing,conjugateSchwartz_conjugate] at h
  exact h

set_option maxHeartbeats 6700000 in
private theorem finiteMaterialTime_l2_adjointPairing {T : ℝ} (hT : 0 < T)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
    (U : H1 (E := L²) T) (Q : TimeL2 T L²) (V₀ V₁ : Fin 3 → TimeL2 T L²)
    (hV₀ : ∀ j, ∀ᵐ t ∂timeMeasure T,
      V₀ j t = scalarCoefficientL2 (hv t j [] (by decide)) ((U : Graph T L²).fst t))
    (hV₁ : ∀ j, ∀ᵐ t ∂timeMeasure T,
      V₁ j t = scalarCoefficientL2 (hv t j [j] (by simp)) ((U : Graph T L²).fst t))
    (hQ : ∀ᵐ t ∂timeMeasure T,
      D (Q t) = D ((U : Graph T L²).snd t) + besselConservativeAdvection (hv t) ((U : Graph T L²).fst t))
    (W : H1 (E := L²) T) (hW₀ : trace hT W (leftEndpoint hT.le) = 0)
    (hWT : trace hT W (rightEndpoint hT.le) = 0)
    (φ : ℝ → 𝓢(Space,ℂ)) (V : Fin 3 → TimeL2 T L²)
    (hVal : ∀ᵐ t ∂timeMeasure T, (W : Graph T L²).fst t = (φ t).toLp 2 volume)
    (hDer : ∀ j, ∀ᵐ t ∂timeMeasure T, V j t = (∂_{axis j} (φ t)).toLp 2 volume) :
    ⟪Q,(W : Graph T L²).fst⟫+
      (∑ j : Fin 3, (⟪V₀ j,V j⟫+⟪V₁ j,(W : Graph T L²).fst⟫)) +
        ⟪(U : Graph T L²).fst,(W : Graph T L²).snd⟫ = 0 := by
  let τ := timeMeasure T
  let u := (U : Graph T L²)
  let w := (W : Graph T L²)
  have hSlice : ∀ᵐ t ∂τ, ⟪Q t,w.fst t⟫+
        (∑ j : Fin 3, (⟪V₀ j t,V j t⟫ + ⟪V₁ j t,w.fst t⟫)) =
        ⟪u.snd t,w.fst t⟫ := by
    filter_upwards [hQ,hVal,ae_all_iff.mpr hDer,ae_all_iff.mpr hV₀,ae_all_iff.mpr hV₁]
      with t hqt hwt hD hA hB
    simp only [w,hwt,hD,hA,hB]
    exact conservativeMaterial_l2_innerTest (v t) (hv t) (u.fst t) (u.snd t) (Q t) hqt (φ t)
  have hL (j : Fin 3) : Integrable (fun t => ⟪V₀ j t,V j t⟫) τ :=
    L2.integrable_inner (V₀ j) (V j)
  have hR (j : Fin 3) : Integrable (fun t => ⟪V₁ j t,w.fst t⟫) τ :=
    L2.integrable_inner (V₁ j) w.fst
  have hInt (j : Fin 3) : Integrable (fun t => ⟪V₀ j t,V j t⟫+⟪V₁ j t,w.fst t⟫) τ :=
    (hL j).add (hR j)
  have hInner (F G : TimeL2 T L²) : (∫ t, ⟪F t,G t⟫ ∂τ) = ⟪F,G⟫ :=
    (L2.inner_def (𝕜 := ℝ) F G).symm
  have hS := integral_congr_ae hSlice
  rw [integral_add (L2.integrable_inner Q w.fst)
    (integrable_finsetSum Finset.univ fun j _ => hInt j),
    integral_finsetSum Finset.univ (fun j _ => hInt j),hInner Q w.fst,hInner u.snd w.fst] at hS
  have hTerms :
      (∑ j : Fin 3, ∫ t, ⟪V₀ j t,V j t⟫+⟪V₁ j t,w.fst t⟫ ∂τ) =
        ∑ j : Fin 3, (⟪V₀ j,V j⟫+⟪V₁ j,w.fst⟫) := by
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_add (hL j) (hR j),hInner,hInner]
  rw [hTerms] at hS
  have hP : ⟪u.snd,w.fst⟫+⟪u.fst,w.snd⟫ = 0 := by
    simpa only [u,w,hW₀,hWT,inner_zero_right,sub_self] using H1_inner_time_parts hT U W
  change ⟪Q,w.fst⟫+
      (∑ j : Fin 3, (⟪V₀ j,V j⟫+⟪V₁ j,w.fst⟫)) + ⟪u.fst,w.snd⟫ = 0
  simpa only [hS] using hP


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
private theorem finiteMaterialTime_volumeAdjoint {T : ℝ} (hT : 0 < T)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
    (hv₀ : ∀ j, MemLp (fun y : SpaceTime => v y.1 j y.2) ⊤ (slabVolume T))
    (hv₁ : ∀ j, MemLp (fun y : SpaceTime => partialCoeff (axis j) (v y.1 j) y.2) ⊤ (slabVolume T))
    (U : H1 (E := L²) T) (Q : TimeL2 T L²)
    (hQ : ∀ᵐ t ∂timeMeasure T, D (Q t) = D ((U : Graph T L²).snd t)+
      besselConservativeAdvection (hv t) ((U : Graph T L²).fst t))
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
      V₀ t = scalarCoefficientL2 (hv t j [] (by decide)) (u t) :=
    exists_timeCoefficientSlice (fun t => v t j) (hv₀ j) (fun t => (hv t j [] (by decide))) u
  have hA₁ (j : Fin 3) : ∃ V₁ : TimeL2 T L², ∀ᵐ t ∂τ,
      V₁ t = scalarCoefficientL2 (hv t j [j] (by simp)) (u t) :=
    exists_timeCoefficientSlice (fun t => partialCoeff (axis j) (v t j)) (hv₁ j)
      (fun t => (hv t j [j] (by simp))) u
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
      (hProduct (V₀ j) (fun t => (hv t j [] (by decide))) (hV₀ j)) (hψdV j)
  have hF₁ (j : Fin 3) :=
    physical_complex_slices_inner_eq (hr.mul' (hv₁ j)) hϕ
      (hProduct (V₁ j) (fun t => (hv t j [j] (by simp))) (hV₁ j)) hψW
  have hJ := finiteMaterialTime_l2_adjointPairing hT v hv U Q V₀ V₁ hV₀ hV₁ hQ W hW₀ hWT φ V hVal hDer
  rw [physical_complex_slices_inner_eq hs hϕ hQs hψW,
    physical_complex_slices_inner_eq hr (hϕd (1,0)) hUr hψdW] at hJ
  simpa only [hF₀,hF₁] using hJ


set_option maxHeartbeats 8300000 in
theorem finiteMaterialTime_volumeAdjoint_realTest {T : ℝ} (hT : 0 < T)
    (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t, BoundedBesselCoefficientWords (v t))
    (hv₀ : ∀ j, MemLp (fun y : SpaceTime => v y.1 j y.2) ⊤ (slabVolume T))
    (hv₁ : ∀ j, MemLp (fun y : SpaceTime => partialCoeff (axis j) (v y.1 j) y.2) ⊤ (slabVolume T))
    (U : H1 (E := L²) T) (Q : TimeL2 T L²)
    (hQ : ∀ᵐ t ∂timeMeasure T, D (Q t) = D ((U : Graph T L²).snd t)+
      besselConservativeAdvection (hv t) ((U : Graph T L²).fst t))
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
  have h := finiteMaterialTime_volumeAdjoint hT v hv hv₀ hv₁ U Q hQ hr hs hUr hQs hψ hKs (hP.trans hS)
  have hψEq (z : SpaceTime) : ψ z = (φ z : ℂ) := rfl
  simpa only [hDer,hψEq,hInner] using h

end ChaplyginBlowup.Sobolev

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 12500000 in
theorem volume_materialAdjoint_of_finiteAcousticGraphs {T : ℝ} (hT : 0 < T)
    {v r s : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hr : MemLp r 2 (slabVolume T)) (hs : MemLp s 2 (slabVolume T))
    (U : Fin 3 → H1 (E := L²c) T) (Q : Fin 3 → TimeL2 T L²c)
    (R S : Fin 3 → SpaceTime → ℂ) :
    let μ := slabVolume T
    let vel (t : ℝ) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    let dv (j : Fin 3) (y : SpaceTime) := partialCoeff (axis j) (vel y.1 j) y.2
    ∀ (hvel : ∀ t, BoundedBesselCoefficientWords (vel t)),
    (∀ j, MemLp (fun y : SpaceTime => vel y.1 j y.2) ⊤ μ) →
    (∀ j, MemLp (dv j) ⊤ μ) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, D (Q i t) = D ((U i : Graph T L²c).snd t)+
      besselConservativeAdvection (hvel t) ((U i : Graph T L²c).fst t)) →
    (∀ i, MemLp (R i) 2 μ) → (∀ i, MemLp (S i) 2 μ) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => R i (t,x)) =ᵐ[volume] (U i : Graph T L²c).fst t) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S i (t,x)) =ᵐ[volume] Q i t) →
    (∀ i, ∀ᵐ y ∂μ, (R i y).re = r y i) → (∀ i, ∀ᵐ y ∂μ, (S i y).re = s y i) →
    ∀ ψ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪r y,materialDerivative v (ψ : SpaceTime → Space) y+
        spatialDivergence v y • ψ y⟫ ∂μ)+(∫ y, ⟪s y,ψ y⟫ ∂μ) = 0 := by
  intro μ vel dv hvel hV hDv hQ hR hS hUr hQs hRr hSs
  apply volume_materialAdjoint_of_scalar_tests hv hr hs
  intro i ψ
  let f := (ψ : SpaceTime → ℝ)
  let w (j : Fin 3) (y : SpaceTime) := v y j
  let d (j : Fin 3) (y : SpaceTime) := (dv j y).re
  let rr (y : SpaceTime) := r y i
  let ss (y : SpaceTime) := s y i
  let I (j : Fin 3) (y : SpaceTime) := w j y*rr y*directional (0,axis j) f y
  let J (j : Fin 3) (y : SpaceTime) := d j y*rr y*f y
  let L (y : SpaceTime) := rr y*directional (1,0) f y
  have hTop (j : Fin 3) : MemLp (w j) ⊤ μ := by
    have h := Complex.reCLM.lipschitz.comp_memLp Complex.reCLM.map_zero (hV j)
    change MemLp (fun y : SpaceTime => ((v y j : ℝ) : ℂ).re) ⊤ μ at h
    simpa only [w,Complex.ofReal_re] using h
  have hTop' (j : Fin 3) : MemLp (d j) ⊤ μ :=
    Complex.reCLM.lipschitz.comp_memLp Complex.reCLM.map_zero (hDv j)
  let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hrr : MemLp rr 2 μ := P.lipschitz.comp_memLp P.map_zero hr
  have hf : MemLp f 2 μ :=
    (ψ.contDiff.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).mono_measure Measure.restrict_le_self
  have hDir (a : SpaceTime) : MemLp (directional a f) 2 μ := by
    have hC : Continuous (directional a f) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hK : HasCompactSupport (directional a f) := ψ.hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ a)
    exact (hC.memLp_of_hasCompactSupport hK).mono_measure Measure.restrict_le_self
  have hI (j : Fin 3) : Integrable (I j) μ :=
    (hrr.mul' (r := 2) (hTop j)).integrable_mul (hDir (0,axis j))
  have hJ (j : Fin 3) : Integrable (J j) μ :=
    (hrr.mul' (r := 2) (hTop' j)).integrable_mul hf
  have hL : Integrable L μ := hrr.integrable_mul (hDir (1,0))
  have hOn : ∀ᵐ y ∂μ, y ∈ (slabInterior T : Set SpaceTime) :=
    ae_restrict_mem (slabInterior T).isOpen.measurableSet
  have hDvEq (y : SpaceTime) (hy : y ∈ (slabInterior T : Set SpaceTime)) (j : Fin 3) :
      dv j y = ((fderiv ℝ (fun x : Space => v (y.1,x)) y.2 (axis j)) j : ℂ) := by
    let C := Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
    have hv' : ContDiff ℝ ∞ (fun x : Space => v (y.1,x)) := by
      apply contDiffOn_univ.1
      exact hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨hy.1,mem_univ _⟩)
    have h := C.hasFDerivAt.comp y.2 (hv'.differentiable (by simp) y.2).hasFDerivAt
    change fderiv ℝ (C ∘ (fun x : Space => v (y.1,x))) y.2 (axis j) = _
    rw [h.fderiv]
    rfl
  have hDiv (y : SpaceTime) (hy : y ∈ (slabInterior T : Set SpaceTime)) :
      spatialDivergence v y = ∑ j : Fin 3, d j y := by
    rw [spatialDivergence,VectorPotential.divergence_eq_coordinate_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show d j y = (dv j y).re from rfl,hDvEq y hy j,Complex.ofReal_re] <;> rfl
  have hOrig := finiteMaterialTime_volumeAdjoint_realTest hT vel hvel hV hDv (U i) (Q i) (hQ i)
    (hR i) (hS i) (hUr i) (hQs i) ψ.contDiff ψ.hasCompactSupport
    (fun y hy => (ψ.tsupport_subset hy).1)
  have hF₀ :
      (∫ y, (S i y).re*f y ∂μ) = ∫ y, ss y*f y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hSs i] with y hy
    rw [hy]
  have hF₁ (j : Fin 3) :
      (∫ y, (vel y.1 j y.2*R i y).re*directional (0,axis j) f y ∂μ) = ∫ y, I j y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hRr i] with y hy
    simp only [I,vel,w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hy,rr]
  have hF₂ (j : Fin 3) :
      (∫ y, (dv j y*R i y).re*f y ∂μ) = ∫ y, J j y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hOn,hRr i] with y hy hri
    simp only [J,d,hDvEq y hy j,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hri,rr]
  have hF₃ :
      (∫ y, (R i y).re*directional (1,0) f y ∂μ) = ∫ y, L y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hRr i] with y hy
    rw [hy]
  change (∫ y, (S i y).re*f y ∂μ)+
      (∑ j : Fin 3, ((∫ y, (vel y.1 j y.2*R i y).re*directional (0,axis j) f y ∂μ)+
        (∫ y, (dv j y*R i y).re*f y ∂μ)))+
      (∫ y, (R i y).re*directional (1,0) f y ∂μ) = 0 at hOrig
  simp only [hF₀,hF₁,hF₂,hF₃] at hOrig
  have hAe : ∀ᵐ y ∂μ,
      rr y*(materialDerivative v f y+spatialDivergence v y*f y) =
        L y+∑ j : Fin 3, (I j y+J j y) := by
    filter_upwards [hOn] with y hy
    rw [materialDerivative_eq_coordinate_sum,hDiv y hy]
    simp only [I,J,L,smul_eq_mul,mul_add,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
    have hTerms (A B : Fin 3 → ℝ) :
        (∑ j, rr y*(A j*B j)) = ∑ j, A j*rr y*B j := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hTerms,hTerms]
    abel
  change (∫ y, rr y*(materialDerivative v f y+spatialDivergence v y*f y) ∂μ)+
    (∫ y, ss y*f y ∂μ) = 0
  have hIJ (j : Fin 3) : Integrable (fun y => I j y+J j y) μ := (hI j).add (hJ j)
  have hSumInt : Integrable (fun y => ∑ j : Fin 3, (I j y+J j y)) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hIJ j)
  have hAdd : (∫ y, L y+∑ j : Fin 3, (I j y+J j y) ∂μ) =
      (∫ y, L y ∂μ)+(∫ y, ∑ j : Fin 3, (I j y+J j y) ∂μ) := integral_add hL hSumInt
  have hIntSum : (∫ y, ∑ j : Fin 3, (I j y+J j y) ∂μ) =
      ∑ j : Fin 3, ∫ y, (I j y+J j y) ∂μ :=
    integral_finsetSum Finset.univ (fun j _ => hIJ j)
  rw [integral_congr_ae hAe,hAdd,hIntSum]
  have hSum :
      (∑ j : Fin 3, ∫ y, (I j y+J j y) ∂μ) = ∑ j, ((∫ y, I j y ∂μ)+(∫ y, J j y ∂μ)) :=
    Finset.sum_congr rfl (fun j _ => integral_add (hI j) (hJ j))
  rw [hSum]
  linarith only [hOrig]


set_option maxHeartbeats 31500000 in
theorem exists_finiteMaterialJacobiSources_of_timeGraphs {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hUpper : slabMassMeasure T ρ ≤ ENNReal.ofReal C • slabVolume T)
    (hLower : slabVolume T ≪ slabMassMeasure T ρ)
    (G : MassSlabL2 T ρ) (hG : MemLp (G : SpaceTime → Space) 2 (slabVolume T))
    (U : Fin 3 → H1 (E := L²c) T) (V V₀ : Fin 3 → TimeL2 T L²c) :
    let μ := slabVolume T
    let τ := timeMeasure T
    let vel (t : ℝ) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    let dv (j : Fin 3) (y : SpaceTime) := partialCoeff (axis j) (vel y.1 j) y.2
    ∀ (hvel : ∀ t, BoundedBesselCoefficientWords (vel t)),
    (∀ j, MemLp (fun y : SpaceTime => vel y.1 j y.2) ⊤ μ) → (∀ j, MemLp (dv j) ⊤ μ) →
    (∀ i, ∀ᵐ t ∂τ, (fun x => (G (t,x) i : ℂ)) =ᵐ[volume] V i t) →
    (∀ i, ∀ᵐ t ∂τ, D (V i t-V₀ i t) = D ((U i : Graph T L²c).snd t)+
      besselConservativeAdvection (hvel t) ((U i : Graph T L²c).fst t)) →
    ∃ (G₀ G₁ : MassSlabL2 T ρ) (F₀ F₁ : Fin 3 → SpaceTime → ℂ),
      (∀ i, ∀ᵐ t ∂τ, (fun x => F₀ i (t,x)) =ᵐ[volume] V₀ i t) ∧
      (∀ i, ∀ᵐ t ∂τ, (fun x => F₁ i (t,x)) =ᵐ[volume] (U i : Graph T L²c).fst t) ∧
      (∀ i, ∀ᵐ y ∂μ, (F₀ i y).re = G₀ y i) ∧ (∀ i, ∀ᵐ y ∂μ, (F₁ i y).re = G₁ y i) ∧
      ‖G₀‖ ≤ Real.sqrt C*(∑ i,‖V₀ i‖) ∧
      ‖G₁‖ ≤ Real.sqrt C*(∑ i,‖(U i : Graph T L²c).fst‖) ∧
      ∀ φ : 𝓓(slabInterior T,Space),
        (∫ y, ⟪G₁ y,materialDerivative v (φ : SpaceTime → Space) y+
          spatialDivergence v y • φ y⟫ ∂μ)+
        (∫ y, ⟪(G-G₀ : MassSlabL2 T ρ) y,φ y⟫ ∂μ) = 0 := by
  intro μ τ vel dv hvel hV hDv hRep hEq
  obtain ⟨G₀,F₀,hG₀,hF₀,hSlice₀,hReal₀,hG₀N⟩ := exists_massSlabField_of_timeComplexComponents hC hUpper hLower V₀
  obtain ⟨G₁,F₁,hG₁,hF₁,hSlice₁,hReal₁,hG₁N⟩ :=
    exists_massSlabField_of_timeComplexComponents hC hUpper hLower (fun i => (U i : Graph T L²c).fst)
  let s := G-G₀
  let Q (i : Fin 3) := V i-V₀ i
  let R (i : Fin 3) (y : SpaceTime) := (G y i : ℂ)-F₀ i y
  have hMassSub : ∀ᵐ y ∂μ, s y = G y-G₀ y := hLower.ae_le (Lp.coeFn_sub G G₀)
  have hs : MemLp (s : SpaceTime → Space) 2 μ := (memLp_congr_ae hMassSub).2 (hG.sub hG₀)
  have hR (i : Fin 3) : MemLp (R i) 2 μ := by
    let P := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    exact (P.lipschitz.comp_memLp P.map_zero hG).sub (hF₀ i)
  have hReadR (i : Fin 3) : ∀ᵐ y ∂μ, (R i y).re = s y i := by
    filter_upwards [hMassSub,hReal₀ i] with y hSub hReal
    simp only [R,Complex.sub_re,Complex.ofReal_re,hSub,PiLp.sub_apply,hReal]
  have hReadQ (i : Fin 3) : ∀ᵐ t ∂τ, (fun x => R i (t,x)) =ᵐ[volume] Q i t := by
    filter_upwards [hRep i,hSlice₀ i,Lp.coeFn_sub (V i) (V₀ i)] with t hG hG₀ hQ
    rw [show Q i t = V i t-V₀ i t from hQ]
    filter_upwards [hG,hG₀,Lp.coeFn_sub (V i t) (V₀ i t)] with x hu h₀ ht
    rw [ht]
    change (G (t,x) i : ℂ)-F₀ i (t,x) = V i t x-V₀ i t x
    rw [hu,h₀]
  have hGraph (i : Fin 3) : ∀ᵐ t ∂τ, D (Q i t) = D ((U i : Graph T L²c).snd t)+
      besselConservativeAdvection (hvel t) ((U i : Graph T L²c).fst t) := by
    filter_upwards [hEq i,Lp.coeFn_sub (V i) (V₀ i)] with t h ht
    rw [show Q i t = V i t-V₀ i t from ht]
    exact h
  refine ⟨G₀,G₁,F₀,F₁,hSlice₀,hSlice₁,hReal₀,hReal₁,hG₀N,hG₁N,?_⟩
  exact volume_materialAdjoint_of_finiteAcousticGraphs hT hv hG₁ hs U Q F₁ R
    hvel hV hDv hGraph hF₁ hR hSlice₁ hReadQ hReal₁ hReadR

end ChaplyginBlowup.Acoustic
