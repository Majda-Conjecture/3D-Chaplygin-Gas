import ChaplyginBlowup.AcousticPhysicalFluxErrorRepresentative
import ChaplyginBlowup.AcousticSpatialConvolutionFlux
import ChaplyginBlowup.AcousticSpatialFluxSourceCost
import ChaplyginBlowup.SmoothFourierCoefficientWords

/-! The actual spatial flux error gives the ordinary Sobolev source used
in the closed laws, with its real divergence and gradient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

local notation "Fibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 4600000 in
/-- The actual pressure-flux divergence and potential-flux gradient of the
same physical spatial convolution give canonical ordinary sources whose
original source norms tend to zero on the finite slab. -/
theorem exists_actualSpatialFluxError_sources_closedSlab {T : ℝ} (hT : 0 < T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), c z ≠ 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hA : ∀ t ∈ Icc 0 T, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ⊤ (volume : Measure Space))
    (hS : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x)))
    {U : Variables ℝ} (u : TimeL2 T EnergySpace)
    (hu : ∀ᵐ t ∂timeMeasure T, (u t : Space → Fibre) =ᵐ[volume] fun x => U.kineticPair (t,x))
    (hLoc : ∀ᵐ t ∂timeMeasure T, LocallyIntegrable (fun x => U.kineticPair (t,x)) volume ∧
      LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (U.kineticPair (t,x))) volume)
    {K : Set Space} (hK : IsCompact K)
    (huK : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, x ∉ K → u t x = 0) :
    let τ := timeMeasure T
    ∃ F : ℕ → Variables ℝ,
      (∀ n, (F n).Sobolev τ) ∧ Tendsto (fun n => ordinaryNorm τ (F n).kinetic) atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ t ∂τ,
        let C (x : Space) := (physicalSpatialFluxError n c v U (t,x)).fst
        let D (x : Space) := (physicalSpatialFluxError n c v U (t,x)).snd
        ∀ᵐ x ∂volume, (F n).p (t,x) = divergence D x ∧
          (F n).q (t,x) = gradient C x ∧ (F n).potential (t,x) = C x := by
  intro τ
  obtain ⟨E,D,hE,hD,hSrc,_,hD₀⟩ :=
    acousticFluxPair_mollificationError_sobolev_of_closedSlab hT hc hn hv hA hK u huK
  let B := productL2Slices (E := Fibre) (μ := τ) (ν := (volume : Measure Space))
  let F (n : ℕ) : Variables ℝ :=
    ⟨fun z => ∑ i : Fin 3, (B.symm (D i n) z).snd i,
      fun z => WithLp.toLp 2 (fun i : Fin 3 => (B.symm (D i n) z).fst),
      fun z => (B.symm (E n) z).fst⟩
  refine ⟨F,hSrc,ordinaryNorm_spatialFluxError_tendsto_zero hT.le E D hD₀,?_⟩
  intro n
  have hE' := spatialFluxError_ae_representation hT.le hA u hu n (E n) (hE n)
  have hT' : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hB (W : TimeL2 T EnergySpace) : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, W t x = B.symm W (t,x) := by
    have h := productL2Slices_ae (B.symm W)
    change ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, B (B.symm W) t x = B.symm W (t,x) at h
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  filter_upwards [hE',ae_all_iff.mpr (fun i => hD n i),hLoc,hS,hT',hB (E n),
    ae_all_iff.mpr (fun i => hB (D i n))] with t htE htD hLi hSmooth ht hBE hBD
  intro C V
  let X (x : Space) := physicalSpatialFluxError n c v U (t,x)
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let κ := spatialSmoothingTest n
  have hAₛ : ContDiff ℝ ∞ (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) :=
    contDiffOn_univ.mp (acousticFluxPairMap_contDiffOn hSmooth.1.contDiffOn
      (fun x _ => hn (t,x) ⟨ht,trivial⟩) hSmooth.2.contDiffOn)
  have hX : ContDiff ℝ ∞ X := (spatialConvolution_smooth_of_locallyIntegrable κ hLi.2).sub
    (hAₛ.clm_apply (spatialConvolution_smooth_of_locallyIntegrable κ hLi.1))
  have hDX (i : Fin 3) : ∀ᵐ x ∂volume, B.symm (D i n) (t,x) = fderiv ℝ X x (axis i) :=
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (hBD i))
      ((htD i).ae_eq_fderiv_of_contDiff hX htE)
  have hEX : ∀ᵐ x ∂volume, B.symm (E n) (t,x) = X x :=
    Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hBE) htE
  filter_upwards [ae_all_iff.mpr hDX,hEX] with x hxD hxE
  have hDP : fderiv ℝ C x = P.comp (fderiv ℝ X x) :=
    (P.hasFDerivAt.comp x (hX.differentiable (by simp) x).hasFDerivAt).fderiv
  have hDQ : fderiv ℝ V x = Q.comp (fderiv ℝ X x) :=
    (Q.hasFDerivAt.comp x (hX.differentiable (by simp) x).hasFDerivAt).fderiv
  refine ⟨?_,?_,congrArg P hxE⟩
  · change (∑ i : Fin 3, (B.symm (D i n) (t,x)).snd i) = divergence V x
    rw [divergence,hDQ]
    apply Finset.sum_congr rfl
    intro i _
    rw [hxD i]
    rfl
  · apply PiLp.ext
    intro i
    change (B.symm (D i n) (t,x)).fst = gradient C x i
    rw [hxD i,← inner_axis,inner_gradient_left,hDP]
    rfl

end ChaplyginBlowup.Acoustic
