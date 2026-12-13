import ChaplyginBlowup.AcousticSameCutoffMollifiedLaws
import ChaplyginBlowup.AcousticActualFamilyMollifiedSourceBudgets
import ChaplyginBlowup.AcousticCutoffSourceRepresentation
import ChaplyginBlowup.AcousticFamilySpatialConvolutionMixedEstimate
import ChaplyginBlowup.AcousticFluxClosedSlabBound
import ChaplyginBlowup.AcousticCutoffEnvelopeBudget

/-! The actual finite collection of compact approximations of the same
weak acoustic solutions satisfies one closed-slab mixed estimate. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 16000000 in
/-- Use one physical cutoff and then one spatial mollifier for the whole
array. The constants are fixed before the index set, time and sources. -/
theorem finite_acoustic_actual_family_cutoff_spatial_estimate {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {T : ℝ} (hT : 0 < T)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} {U F W : A → Variables ℝ} {B : ℝ → ℝ},
    (∀ a, WeakBalanceOn (Ioo 0 T) (U a).p
      (fun z => vectorFlux (c z) (v z) ((U a).q z) ((U a).p z)) ((F a).p+(W a).p)) →
    (∀ a, WeakBalanceOn (Ioo 0 T) (U a).potential 0
      (fun z => scalarFlux (c z) (v z) ((U a).q z) ((U a).p z)+((F a).potential+(W a).potential) z)) →
    (∀ a, (U a).Sobolev (timeMeasure T)) → (∀ a, (F a).Sobolev (timeMeasure T)) →
    (∀ a, (W a).Sobolev (timeMeasure T)) →
    (∀ a, MemLp (U a).p 2 ((timeMeasure T).prod volume)) →
    (∀ a, MemLp (U a).q 2 ((timeMeasure T).prod volume)) →
    ordinaryNorm (timeMeasure T) (familyKinetic F) ≠ ⊤ → sourceNorm (timeMeasure T) (familyKinetic W) ≠ ⊤ →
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
    ∀ (P : A → Trace T ScalarL2) (Ψ : A → Trace T Potential) (Q : A → Trace T SpatialL2),
    (∀ a t, (Ψ a t,Q a t) ∈ homogeneousSpace (volume : Measure Space)) →
    (∀ a, ∀ᵐ t ∂timeMeasure T, (fun x => (U a).p (t,x)) =ᵐ[volume] (traceExtension hT.le (P a) t : ScalarL2)) →
    (∀ a, ∀ᵐ t ∂timeMeasure T, (fun x => (U a).potential (t,x)) =ᵐ[volume]
      (traceExtension hT.le (Ψ a) t : Potential)) →
    (∀ a, ∀ᵐ t ∂timeMeasure T, (fun x => (U a).q (t,x)) =ᵐ[volume] (traceExtension hT.le (Q a) t : SpatialL2)) →
    ∀ {ε η : ℝ≥0∞}, 0 < ε → ε ≠ ⊤ → 0 < η → η ≠ ⊤ →
    let τ := timeMeasure T
    ∀ᶠ N : ℕ in atTop,
      let R : ℝ := (2:ℝ)^N
      let χ := outerCutoff R
      ∃ Pχ Ψχ : A → Trace T ScalarL2, ∃ Qχ : A → Trace T SpatialL2,
        (∀ a, ∀ᵐ t ∂τ, (fun x => ((U a).spatialCut R).p (t,x)) =ᵐ[volume] traceToLp hT.le (Pχ a) t) ∧
        (∀ a, ∀ᵐ t ∂τ, (fun x => ((U a).spatialCut R).potential (t,x)) =ᵐ[volume] traceToLp hT.le (Ψχ a) t) ∧
        (∀ a, ∀ᵐ t ∂τ, (fun x => ((U a).spatialCut R).q (t,x)) =ᵐ[volume] traceToLp hT.le (Qχ a) t) ∧
        (∀ a (t : Icc (0:ℝ) T), ∀ᵐ x ∂volume, x ∉ tsupport χ → Pχ a t x = 0 ∧ Ψχ a t x = 0) ∧
        (∀ a, Tendsto (fun n => spatialMollifiedTrace n (Pχ a)) atTop (𝓝 (Pχ a))) ∧
        (∀ a, Tendsto (fun n => spatialMollifiedTrace n (Qχ a)) atTop (𝓝 (Qχ a))) ∧
        (∀ a (n : ℕ) (t : Icc (0:ℝ) T),
          let κ := spatialSmoothingTest n
          ((spatialMollifiedTrace n (Pχ a) t : Space → ℝ) =ᵐ[volume]
            spatialConvolution κ (fun y => traceExtension hT.le (Pχ a) t y)) ∧
          ((spatialMollifiedTrace n (Qχ a) t : Space → Space) =ᵐ[volume]
            gradient (spatialConvolution κ (fun y => traceExtension hT.le (Ψχ a) t y)))) ∧
        ∀ᶠ n : ℕ in atTop,
          let κ := spatialSmoothingTest n
          let p (a : A) (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le (Pχ a) z.1 y) z.2
          let ψ (a : A) (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le (Ψχ a) z.1 y) z.2
          (⨆ t : Icc 0 T, familyKineticL2 p ψ t)+
            localEnergy τ (componentNorm fun a => (Variables.ofFields (p a) (ψ a)).size) ≤
            ENNReal.ofReal C*(familyKineticL2 p ψ 0+
              ((ordinaryNorm τ (familyKinetic F)+ε+η)+(sourceNorm τ (familyKinetic W)+ε+η))) := by
  obtain ⟨δ,C,hδ,hC,hEst⟩ := family_spatialConvolution_mixed_estimate_of_laws h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T hT c v U F W B hP hΨ hU hF hW hp hq hFO hWA mc hc hv hS hb ho hDt hDx hm hn hSmall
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
  have hSrc := eventually_family_actual_cutoff_spatiallyMollify_source_costs hT hL hP hΨ hU hF hW hp hq hFO hWA hc
    (fun t ht x => (hPos t ht x).ne') hv hA hS hCoeff hε hε' hη
  have hFo (a : A) := ne_top_of_le_ne_top hFO (ordinaryNorm_le_componentNorm τ (fun a => (F a).kinetic) a)
  have hWa (a : A) := ne_top_of_le_ne_top hWA (sourceNorm_le_componentNorm τ (fun a => (W a).kinetic) a)
  filter_upwards [hSrc] with N hN
  let R : ℝ := (2:ℝ)^N
  let χ := outerCutoff R
  have hR : 0 < R := by dsimp only [R]; positivity
  have hχ := outerCutoff_smooth R
  have hK := outerCutoff_compact hR
  choose Pχ Ψχ Qχ hP₀ hΨ₀ hSupp hPc hΨc hQc hPL hQL hLaws using fun a : A =>
    exists_acoustic_cutoff_spatial_laws_same_traces hT (hP a) (hΨ a) (hU a) (hF a) (hW a) (hp a) (hq a)
      (hFo a) (hWa a) mc hc hv hPos (P a) (Ψ a) (Q a) (hHom a) (hPt a) (hΨt a) (hQt a) hχ hK
  obtain ⟨hCut,hLoc,E,hE,hErr,hCost⟩ := hN
  refine ⟨Pχ,Ψχ,Qχ,hPc,hΨc,hQc,hSupp,hPL,hQL,fun a n => (hLaws a n).1,?_⟩
  let O (a : A) : Variables ℝ := ⟨cutPressureSourceOfWeakGradient χ c (U a) (F a).p v,
      fun z => ((F a).spatialCut R).q z+weakPotentialCutGradient χ (U a) v z,
      cutPotentialSource χ (U a).potential (F a).potential v⟩
  let Z (a : A) := (W a).spatialCut R
  have hFloc (a : A) : ∀ᵐ t ∂τ, LocallyIntegrable (fun x => (O a).potential (t,x)) volume ∧
      LocallyIntegrable (fun x => (Z a).potential (t,x)) volume := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hf₀i,hf₁i⟩ := weak_acoustic_cut_mixed_sources_of_original_norms
      hT (hP a) (hΨ a) (hU a) (hF a) (hW a) (hp a) (hq a) (hFo a) (hWa a) hc
      (fun t ht x => (hPos t ht x).ne') hv.continuousOn hχ hK
    filter_upwards [hf₀i.prod_right_ae,hf₁i.prod_right_ae] with t h₀t h₁t
    exact ⟨h₀t.locallyIntegrable,h₁t.locallyIntegrable⟩
  have hSpatial : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c (t,x)) ∧
      (∀ x, c (t,x) ≠ 0) ∧ ContDiff ℝ ∞ (fun x => v (t,x)) := by
    filter_upwards [hTime,hS] with t ht hs
    exact ⟨hs.1,fun x => (hPos t ht x).ne',hs.2⟩
  filter_upwards [hCost] with n hnCost
  let κ := spatialSmoothingTest n
  let p (a : A) (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le (Pχ a) z.1 y) z.2
  let ψ (a : A) (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le (Ψχ a) z.1 y) z.2
  let J (X : Variables ℝ) : Variables ℝ :=
    ⟨spatiallyMollify n X.p,spatiallyMollify n X.q,spatiallyMollify n X.potential⟩
  let G₀ (a : A) := cutPressureSourceOfWeakGradient χ c (U a) (F a).p v
  let G₁ (a : A) := cutField χ (W a).p
  let f₀ (a : A) := cutPotentialSource χ (U a).potential (F a).potential v
  let f₁ (a : A) := cutField χ (W a).potential
  let X (a : A) (z : SpaceTime) :=
    vectorFlux (c z) (v z) (localizedGradient χ (U a).potential (U a).q z) (cutField χ (U a).p z)
  let D (a : A) (z : SpaceTime) :=
    scalarFlux (c z) (v z) (localizedGradient χ (U a).potential (U a).q z) (cutField χ (U a).p z)
  let q (a : A) (t : ℝ) := gradient (fun x => ψ a (t,x))
  let G (a : A) (z : SpaceTime) := divergence (spatialConvolution κ (fun y => X a (z.1,y))) z.2+
    spatialConvolution κ (fun y => (G₀ a+G₁ a) (z.1,y)) z.2-
      divergence (fun y => vectorFlux (c (z.1,y)) (v (z.1,y)) (q a z.1 y) (p a (z.1,y))) z.2
  let f (a : A) (z : SpaceTime) := spatialConvolution κ (fun y => (D a+(f₀ a+f₁ a)) (z.1,y)) z.2-
    scalarFlux (c z) (v z) (q a z.1 z.2) (p a z)
  have hRep (a : A) := spatialConvolution_cutoff_source_representation hT.le n (hU a) (hCut a).1 (hCut a).2
    (Pχ a) (Ψχ a) (hPc a) (hΨc a) hSpatial
    (G := G a) (f := f a) (hLoc a) (hFloc a) (hErr n a) (hLaws a n).2.2.2
  have hoFin : ordinaryNorm τ (familyKinetic fun a => J (O a)+E n a) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hFO,hε'⟩,hη'⟩) hnCost.1
  have hzFin : sourceNorm τ (familyKinetic fun a => J (Z a)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hWA,hε'⟩,hη'⟩) hnCost.2
  have hRad (a : A) := (hLaws a n).2.2.1
  have hE₀ (a : A) := (hLaws a n).2.1.2
  have hN₀ := hEst hT Pχ Ψχ κ hK.isCompact
    (fun a t => (hSupp a t).mono fun x hx hx' => (hx hx').1)
    (fun a t => (hSupp a t).mono fun x hx hx' => (hx hx').2)
    (G := G) (f := f) mc hc hv hb ho hDt hDx hm hn hSmall (fun a => J (O a)+E n a) (fun a => J (Z a))
    (fun a => (hE n a).1) (fun a => (hE n a).2) hoFin hzFin hRep ?_ (fun r hr a => hRad a r hr)
  · exact hN₀.trans (mul_le_mul_right (add_le_add_right (add_le_add hnCost.1 hnCost.2) _) _)
  · intro a t ht
    simpa only [energyWork,Variables.ofFields,add_assoc,G,f,κ,p,ψ,q,X,D,G₀,G₁,f₀,f₁,χ] using
      hE₀ a 0 t ⟨le_rfl,hT.le⟩ ht ht.1

end ChaplyginBlowup.Acoustic
