import ChaplyginBlowup.AcousticCutoffStateL2
import ChaplyginBlowup.AcousticActualFluxSourceSplit

/-! The closed-slab flux-error theorem with the actual cutoff state as
its input, keeping the pressure and potential terms explicitly. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 3000000 in
/-- For the outer cutoff of the physical acoustic state, the actual
ordinary commutator vanishes in the original ordinary source norm.
The hypotheses refer to the original coefficients and the original state. -/
theorem exists_spatialCut_actualFluxError {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), c z ≠ 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hA : ∀ t ∈ Icc 0 T, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ⊤ (volume : Measure Space))
    (hS : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x)))
    {U : Variables ℝ} (hU : U.Sobolev (timeMeasure T))
    (hp : MemLp U.p 2 ((timeMeasure T).prod volume)) (hq : MemLp U.q 2 ((timeMeasure T).prod volume)) :
    let τ := timeMeasure T
    let V := U.spatialCut R
    (∀ᵐ t ∂τ, LocallyIntegrable (fun x => V.kineticPair (t,x)) volume ∧
      LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (V.kineticPair (t,x))) volume) ∧
    ∃ E : ℕ → Variables ℝ,
      (∀ n, (E n).Sobolev τ) ∧ Tendsto (fun n => ordinaryNorm τ (E n).kinetic) atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ t ∂τ,
        let C (x : Space) := (physicalSpatialFluxError n c v V (t,x)).fst
        let D (x : Space) := (physicalSpatialFluxError n c v V (t,x)).snd
        ∀ᵐ x ∂volume, (E n).p (t,x) = divergence D x ∧
          (E n).q (t,x) = gradient C x ∧ (E n).potential (t,x) = C x := by
  intro τ V
  obtain ⟨u,hu,huK⟩ := hU.exists_spatialCut_kineticPair_l2 hp hq hR
  have hT' : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hLoc : ∀ᵐ t ∂τ, LocallyIntegrable (fun x => V.kineticPair (t,x)) volume ∧
      LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (V.kineticPair (t,x))) volume := by
    filter_upwards [hu,hT'] with t hRep ht
    let A := spatialCoefficientL2 (hA t ht)
    have hARep := spatialCoefficientL2_ae (hA t ht) (u t)
    have h : (A (u t) : Space → WithLp 2 (ℝ × Space)) =ᵐ[volume]
        fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (V.kineticPair (t,x)) := by
      filter_upwards [hARep,hRep] with x hx hux
      exact hx.trans (congrArg (acousticFluxPairMap (c (t,x)) (v (t,x))) hux)
    exact ⟨((Lp.memLp (u t)).locallyIntegrable (by norm_num)).congr hRep,
      ((Lp.memLp (A (u t))).locallyIntegrable (by norm_num)).congr h⟩
  exact ⟨hLoc,exists_actualSpatialFluxError_sources_closedSlab hT hc hn hv hA hS u hu hLoc
    (outerCutoff_compact hR).isCompact huK⟩

end ChaplyginBlowup.Acoustic
