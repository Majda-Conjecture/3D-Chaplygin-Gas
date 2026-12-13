import ChaplyginBlowup.AcousticSameCutoffMollifiedLaws
import ChaplyginBlowup.AcousticActualMollifiedSourceBudgets
import ChaplyginBlowup.AcousticCutoffSourceRepresentation
import ChaplyginBlowup.AcousticSpatialConvolutionMixedEstimate
import ChaplyginBlowup.AcousticFluxClosedSlabBound
import ChaplyginBlowup.AcousticCutoffEnvelopeBudget

/-! For the same original weak solution, the actual compact spatial
approximations already obey the manuscript's assembled acoustic estimate. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 11500000 in
/-- The original sources and background control actual cutoffs and then
actual spatial smoothing of the same weak solution. The constants are
chosen before time, original state, sources, cutoff, and smoothing index. -/
theorem finite_acoustic_actual_cutoff_spatial_estimate {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {T : ℝ} (hT : 0 < T)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} {U F W : Variables ℝ} {B : ℝ → ℝ},
    WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) (F.p+W.p) →
    WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+(F.potential+W.potential) z) →
    U.Sobolev (timeMeasure T) → F.Sobolev (timeMeasure T) → W.Sobolev (timeMeasure T) →
    MemLp U.p 2 ((timeMeasure T).prod volume) → MemLp U.q 2 ((timeMeasure T).prod volume) →
    ordinaryNorm (timeMeasure T) F.kinetic ≠ ⊤ → sourceNorm (timeMeasure T) W.kinetic ≠ ⊤ →
    Measurable c → ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ x : Space, v (t,-x) = -v (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ x : Space, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
    (∀ᵐ t ∂timeMeasure T, ∀ x : Space, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
    AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
    eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    ∀ (P : Trace T ScalarL2) (Ψ : Trace T Potential) (Q : Trace T SpatialL2),
    (∀ t, (Ψ t,Q t) ∈ homogeneousSpace (volume : Measure Space)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => U.p (t,x)) =ᵐ[volume] (traceExtension hT.le P t : ScalarL2)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => U.potential (t,x)) =ᵐ[volume] (traceExtension hT.le Ψ t : Potential)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => U.q (t,x)) =ᵐ[volume] (traceExtension hT.le Q t : SpatialL2)) →
    ∀ {ε η : ℝ≥0∞}, 0 < ε → ε ≠ ⊤ → 0 < η → η ≠ ⊤ →
    let τ := timeMeasure T
    ∀ᶠ N : ℕ in atTop,
      let R : ℝ := (2:ℝ)^N
      let χ := outerCutoff R
      ∃ Pχ Ψχ : Trace T ScalarL2, ∃ Qχ : Trace T SpatialL2,
        (P (leftEndpoint hT.le) = 0 → Pχ (leftEndpoint hT.le) = 0) ∧
        (Ψ (leftEndpoint hT.le) = 0 → Ψχ (leftEndpoint hT.le) = 0) ∧
        (∀ᵐ t ∂τ, (fun x => (U.spatialCut R).p (t,x)) =ᵐ[volume] traceToLp hT.le Pχ t) ∧
        (∀ᵐ t ∂τ, (fun x => (U.spatialCut R).potential (t,x)) =ᵐ[volume] traceToLp hT.le Ψχ t) ∧
        (∀ᵐ t ∂τ, (fun x => (U.spatialCut R).q (t,x)) =ᵐ[volume] traceToLp hT.le Qχ t) ∧
        (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ tsupport χ → Pχ t x = 0 ∧ Ψχ t x = 0) ∧
        Tendsto (fun n => spatialMollifiedTrace n Pχ) atTop (𝓝 Pχ) ∧
        Tendsto (fun n => spatialMollifiedTrace n Qχ) atTop (𝓝 Qχ) ∧
        (∀ n : ℕ, ∀ t : Icc (0:ℝ) T,
          let κ := spatialSmoothingTest n
          ((spatialMollifiedTrace n Pχ t : Space → ℝ) =ᵐ[volume]
            spatialConvolution κ (fun y => traceExtension hT.le Pχ t y)) ∧
          ((spatialMollifiedTrace n Qχ t : Space → Space) =ᵐ[volume]
            gradient (spatialConvolution κ (fun y => traceExtension hT.le Ψχ t y)))) ∧
        ∀ᶠ n : ℕ in atTop,
          let κ := spatialSmoothingTest n
          let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Pχ z.1 y) z.2
          let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψχ z.1 y) z.2
          (⨆ t : Icc 0 T, kineticL2 p ψ t)+localEnergy τ (Variables.ofFields p ψ).size ≤
            ENNReal.ofReal C*(kineticL2 p ψ 0+
              ((ordinaryNorm τ F.kinetic+ε+η)+(sourceNorm τ W.kinetic+ε+η))) := by
  obtain ⟨δ,C,hδ,hC,hEst⟩ := spatialConvolution_mixed_estimate_of_laws h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT c v U F W B hP hΨ hU hF hW hp hq hFO hWA mc hc hv hS hb ho hDt hDx hm hn hSmall
    P Ψ Q hHom hPt hΨt hQt ε η hε hε' hη hη' τ
  have hTime : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hPos (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : 0 < c (t,x) := h₀.trans_le (hb t ht x).1
  have hVel (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : ‖v (t,x)‖ ≤ cMax :=
    ((hb t ht x).2.2.trans (by simpa using mul_le_mul_of_nonneg_right hsub.le (hPos t ht x).le)).trans
      (hb t ht x).2.1
  have hCMax : 0 ≤ cMax := (h₀.trans_le h₁).le
  have hA := acousticFluxPairMap_memLp_top_on_closedSlab h₀ hc hv
    (fun t ht x => ⟨(hb t ht x).1,(hb t ht x).2.1,hVel t ht x⟩)
  have hNormFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSmall
  obtain ⟨hL,hCoeff⟩ := weakCutoff_coefficients_of_radial_envelope hT h₀ hCMax hc hv
    (fun t ht x => ⟨(hb t ht x).1,hVel t ht x⟩) hDx hm hn hNormFin
  have hSrc := eventually_actual_cutoff_spatiallyMollify_source_costs hT hL hP hΨ hU hF hW hp hq hFO hWA hc
    (fun t ht x => (hPos t ht x).ne') hv hA hS hCoeff hε hε' hη
  filter_upwards [hSrc] with N hN
  let R : ℝ := (2:ℝ)^N
  let χ := outerCutoff R
  have hR : 0 < R := by dsimp only [R]; positivity
  have hχ := outerCutoff_smooth R
  have hK := outerCutoff_compact hR
  obtain ⟨Pχ,Ψχ,Qχ,hP₀,hΨ₀,hSupp,hPc,hΨc,hQc,hPL,hQL,hLaws⟩ :=
    exists_acoustic_cutoff_spatial_laws_same_traces hT hP hΨ hU hF hW hp hq hFO hWA mc hc hv hPos
      P Ψ Q hHom hPt hΨt hQt hχ hK
  obtain ⟨hLoc,E,hE,hErr,hCost⟩ := hN
  refine ⟨Pχ,Ψχ,Qχ,hP₀,hΨ₀,hPc,hΨc,hQc,hSupp,hPL,hQL,fun n => (hLaws n).1,?_⟩
  obtain ⟨_,_,_,_,_,_,_,hG₀i,_,hf₀i,hf₁i⟩ := weak_acoustic_cut_mixed_sources_of_original_norms
    hT hP hΨ hU hF hW hp hq hFO hWA hc (fun t ht x => (hPos t ht x).ne') hv.continuousOn hχ hK
  let O : Variables ℝ := ⟨cutPressureSourceOfWeakGradient χ c U F.p v,
      fun z => (F.spatialCut R).q z+weakPotentialCutGradient χ U v z,cutPotentialSource χ U.potential F.potential v⟩
  let Z := W.spatialCut R
  have hO : O.Sobolev τ := canonical_actual_ordinary_cutoff_source hT hU hF hv (hS.mono fun _ ht => ht.2) hR hG₀i.1
  have hZ := hW.spatialCut_preserves hR
  have hFloc : ∀ᵐ t ∂τ, LocallyIntegrable (fun x => O.potential (t,x)) volume ∧
      LocallyIntegrable (fun x => Z.potential (t,x)) volume := by
    filter_upwards [hf₀i.prod_right_ae,hf₁i.prod_right_ae] with t h₀t h₁t
    exact ⟨h₀t.locallyIntegrable,h₁t.locallyIntegrable⟩
  have hSpatial : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c (t,x)) ∧
      (∀ x, c (t,x) ≠ 0) ∧ ContDiff ℝ ∞ (fun x => v (t,x)) := by
    filter_upwards [hTime,hS] with t ht hs
    exact ⟨hs.1,fun x => (hPos t ht x).ne',hs.2⟩
  filter_upwards [hCost] with n hnCost
  let κ := spatialSmoothingTest n
  let p (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Pχ z.1 y) z.2
  let ψ (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le Ψχ z.1 y) z.2
  let J (X : Variables ℝ) : Variables ℝ :=
    ⟨spatiallyMollify n X.p,spatiallyMollify n X.q,spatiallyMollify n X.potential⟩
  let G₀ := cutPressureSourceOfWeakGradient χ c U F.p v
  let G₁ := cutField χ W.p
  let f₀ := cutPotentialSource χ U.potential F.potential v
  let f₁ := cutField χ W.potential
  let A (z : SpaceTime) := vectorFlux (c z) (v z) (localizedGradient χ U.potential U.q z) (cutField χ U.p z)
  let D (z : SpaceTime) := scalarFlux (c z) (v z) (localizedGradient χ U.potential U.q z) (cutField χ U.p z)
  let q (t : ℝ) := gradient (fun x => ψ (t,x))
  let G (z : SpaceTime) := divergence (spatialConvolution κ (fun y => A (z.1,y))) z.2+
    spatialConvolution κ (fun y => (G₀+G₁) (z.1,y)) z.2-
      divergence (fun y => vectorFlux (c (z.1,y)) (v (z.1,y)) (q z.1 y) (p (z.1,y))) z.2
  let f (z : SpaceTime) := spatialConvolution κ (fun y => (D+(f₀+f₁)) (z.1,y)) z.2-
    scalarFlux (c z) (v z) (q z.1 z.2) (p z)
  have hRep := spatialConvolution_cutoff_source_representation hT.le n hU hO hZ Pχ Ψχ hPc hΨc hSpatial
    (G := G) (f := f) hLoc hFloc (hErr n) (hLaws n).2.2.2
  have hoFin : ordinaryNorm τ (J O+E n).kinetic ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hFO,hε'⟩,hη'⟩) hnCost.1
  have hzFin : sourceNorm τ (J Z).kinetic ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hWA,hε'⟩,hη'⟩) hnCost.2
  have hRad := (hLaws n).2.2.1
  have hE₀ := (hLaws n).2.1.2
  have hN₀ := hEst hT Pχ Ψχ κ hK.isCompact
    (fun t => (hSupp t).mono fun x hx hx' => (hx hx').1)
    (fun t => (hSupp t).mono fun x hx hx' => (hx hx').2)
    (G := G) (f := f) mc hc hv hb ho hDt hDx hm hn hSmall (J O+E n) (J Z)
    (hE n).1 (hE n).2 hoFin hzFin hRep ?_ hRad
  · exact hN₀.trans (mul_le_mul_right (add_le_add_right (add_le_add hnCost.1 hnCost.2) _) _)
  · intro t ht
    simpa only [energyWork,Variables.ofFields,add_assoc,G,f,κ,p,ψ,q,A,D,G₀,G₁,f₀,f₁,χ] using hE₀ 0 t ⟨le_rfl,hT.le⟩ ht ht.1

end ChaplyginBlowup.Acoustic
