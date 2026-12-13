import ChaplyginBlowup.AcousticFluxRemainderTimeBound
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! Actual spatial derivatives of flux coefficients on the physical slab. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 8500000 in
private theorem memLp_spacetime_orderedFlux_of_bounded_trace {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    {a : SpaceTime → ℝ}
    (ha : ∀ k : List Space, k.length < m → DifferentiableOn ℝ
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' Ioo (0:ℝ) T))
    (hA : HasContinuousBoundedSpatialDerivativesTo m (fun (s : Icc (0:ℝ) T) x => a (s,x)))
    (l : List Space) (hl : l.length ≤ m) :
    MemLp (orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) a) ∞
      ((timeMeasure T).prod (volume : Measure Space)) := by
  obtain ⟨G,hG,hRep⟩ := hA l hl
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let p := projIcc 0 T hT
  let f (z : SpaceTime) := G (p z.1) z.2
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have hEval : Continuous (fun z : (Space →ᵇ ℝ) × Space => z.1 z.2) := continuous_eval
  have hf : Continuous f :=
    hEval.comp (((hG.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd)
  have hMem : MemLp f ∞ μ := memLp_top_of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun z => ((G (p z.1)).norm_coe_le_norm z.2).trans (hC _ (mem_univ _)))
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0:ℝ) T := by
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  apply hMem.ae_eq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hTime] with z hz
  let s : Icc (0:ℝ) T := ⟨z.1,Ioo_subset_Icc_self hz⟩
  have hp : p z.1 = s := projIcc_of_mem hT s.property
  change G (p z.1) z.2 = _
  rw [hp,hRep]
  exact congrFun (orderedFluxSlice_eq_of_differentiable_words isOpen_Ioo hz l (fun k hk => ha k (hk.trans_le hl))) z.2

set_option maxHeartbeats 11500000 in
/-- Realize the bounded spacetime coefficient words of the scalar flux from
the actual finite sound-speed and velocity Sobolev trace. The two spare
spatial derivatives are used for Sobolev embedding on each slice. -/
theorem memLp_acousticFluxCoefficient_words_of_finite_background_contDiffOne {T : ℝ} (hT : 0 ≤ T)
    {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ s, HasSpatialWeakDerivativesTo (m+2) (fun l => B l s))
    (hB₀ : ∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x)))
    (hc₃ : ∀ k : List Space, k.length < m → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) (Prod.fst ⁻¹' Ioo 0 T))
    (hv : ∀ (j : Fin 3) (k : List Space), k.length < m → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z j)) (Prod.fst ⁻¹' Ioo 0 T))
    (hcS : ∀ s : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (s,x)))
    (hvS : ∀ s : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (s,x))) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    ∀ l : List Space, l.length ≤ m →
      let w := l.map fun d => ((0,d) : SpaceTime)
      MemLp (orderedDerivative w (fun z => (c z)^3)) ∞ μ ∧
      ∀ j : Fin 3, MemLp (orderedDerivative w (fun z => v z j)) ∞ μ := by
  intro μ l hl w
  let I := Icc (0:ℝ) T
  let F (s : I) (x : Space) := energyPairMap (c (s,x)-1,v (s,x))
  have hF (s : I) : ContDiff ℝ ∞ (F s) :=
    energyPairMap.contDiff.comp (((hcS s).sub contDiff_const).prodMk (hvS s))
  have hFB : HasContinuousBoundedSpatialDerivativesTo m F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl B F hF hB hB₀
  have hV : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => v (s,x)) :=
    hFB.map (WithLp.sndL 2 ℝ ℝ Space) hF
  have hCS : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => c (s,x)-1) :=
    hFB.map (WithLp.fstL 2 ℝ ℝ Space) hF
  have hC : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => c (s,x)) := by
    simpa only [sub_add_cancel] using hCS.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun s => (hcS s).sub contDiff_const) (fun _ => contDiff_const)
  let M := ContinuousLinearMap.mul ℝ ℝ
  have hC₂ : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => c (s,x)*c (s,x)) :=
    hC.bilinear M hC hcS hcS
  have hC₃' : HasContinuousBoundedSpatialDerivativesTo m
      (fun (s : I) x => (c (s,x)*c (s,x))*c (s,x)) :=
    hC₂.bilinear M hC (fun s => (hcS s).mul (hcS s)) hcS
  have hC₃ : HasContinuousBoundedSpatialDerivativesTo m (fun (s : I) x => c (s,x)^3) := by
    simpa only [pow_succ _ 2,pow_two] using hC₃'
  refine ⟨memLp_spacetime_orderedFlux_of_bounded_trace hT (fun k hk => (hc₃ k hk).differentiableOn (by norm_num)) hC₃ l hl,?_⟩
  intro j
  let D : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  exact memLp_spacetime_orderedFlux_of_bounded_trace hT (fun k hk => (hv j k hk).differentiableOn (by norm_num))
    (hV.map D hvS) l hl


theorem memLp_acousticFluxCoefficient_words_of_finite_background {T : ℝ} (hT : 0 ≤ T)
    {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ s, HasSpatialWeakDerivativesTo (m+2) (fun l => B l s))
    (hB₀ : ∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x)))
    (hc : ContDiffOn ℝ ∞ c (Prod.fst ⁻¹' Ioo (0:ℝ) T))
    (hv : ContDiffOn ℝ ∞ v (Prod.fst ⁻¹' Ioo (0:ℝ) T))
    (hcS : ∀ s : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (s,x)))
    (hvS : ∀ s : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (s,x))) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    ∀ l : List Space, l.length ≤ m →
      let w := l.map fun d => ((0,d) : SpaceTime)
      MemLp (orderedDerivative w (fun z => (c z)^3)) ∞ μ ∧
      ∀ j : Fin 3, MemLp (orderedDerivative w (fun z => v z j)) ∞ μ := by
  have hO : IsOpen (Prod.fst ⁻¹' Ioo (0:ℝ) T : Set SpaceTime) := isOpen_Ioo.preimage continuous_fst
  exact memLp_acousticFluxCoefficient_words_of_finite_background_contDiffOne hT B hB hB₀
    (fun k _ => (orderedDerivative_contDiffOn hO _ (hc.pow 3)).of_le (by simp))
    (fun j k _ => (orderedDerivative_contDiffOn hO _ ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv)).of_le (by simp))
    hcS hvS

end ChaplyginBlowup.Acoustic
