import ChaplyginBlowup.FiniteJacobiMaterialVolumeTest
import ChaplyginBlowup.VolumeMaterialAdjointContinuous
import ChaplyginBlowup.ClosedSlabJointFlow

/-! The same distributional source conversion on a finitely differentiable
time slab. Only the first derivative of the given transport field enters
the adjoint test. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 12500000 in
theorem volume_materialAdjoint_of_finiteAcousticGraphs_contDiffTwo {T : ℝ} (hT : 0 < T)
    {v r s : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v (slabInterior T))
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
  apply volume_materialAdjoint_of_scalar_tests_continuous hv.continuousOn
    (spatialDivergence_contDiffOn_one (slabInterior T).isOpen hv).continuousOn hr hs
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
    have hv' : ContDiff ℝ 2 (fun x : Space => v (y.1,x)) := by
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
theorem exists_finiteMaterialJacobiSources_of_timeGraphs_contDiffTwo {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v (slabInterior T))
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
  exact volume_materialAdjoint_of_finiteAcousticGraphs_contDiffTwo hT hv hG₁ hs U Q F₁ R
    hvel hV hDv hGraph hF₁ hR hSlice₁ hReadQ hReal₁ hReadR

end ChaplyginBlowup.Acoustic
