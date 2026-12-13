import ChaplyginBlowup.OuterReferenceFromExactLayers
import ChaplyginBlowup.OuterVorticalCompactTransfer
import ChaplyginBlowup.OuterInitialSobolevOfPhysicalLimit
import ChaplyginBlowup.OuterInitialReferenceFourierFromSeed
import ChaplyginBlowup.CompactActualTransfer

/-! At fixed Mach number the reference limit, true exterior Cauchy solution
and compact glued solution use one exact sequence and one initial budget. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace ZeroAtInfty ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxRecDepth 6500 in
set_option maxHeartbeats 4800000 in
/-- Starting from exact stages, construct the actual compact solution at
their first limiting peak time. The Sobolev constant is selected before
the Mach number and every reference field. -/
theorem exists_compact_flow_from_exact_layers (m : ℕ) (hm : 0 < m) :
    ∃ Binit : ℝ, 0 < Binit ∧ ∀ {z μ T Mv Mc b K : ℝ}
    (hz : 2 ≤ z) (hμ : 0 < μ) (hT : 0 < T)
    (u : ℕ → Flow) (S τ : ℕ → ℝ) (hS : ∀ n, T < S n) (hu : ∀ n, SolvesOn (u n) (S n))
    (hτ : Monotone τ) (hWindow : ∀ n, τ n ∈ Ico 0 T) (hTime : Tendsto τ atTop (𝓝 T))
    (q : ℕ → ℕ) (hq : Monotone q) (hqTop : Tendsto q atTop atTop) (hq₀ : 3 ≤ q 0)
    (Gv : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
    (Gc : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ))
    (hvD : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => Gv n l t))
    (hcD : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => Gc n l t))
    (hvRep : ∀ n t, (Gv n [] t : Space → Space) =ᵐ[volume] fun x => (u (n+1)).v t x-(u n).v t x)
    (hcRep : ∀ n t, (Gc n [] t : Space → ℝ) =ᵐ[volume] fun x => ((u (n+1)).ρ t x)⁻¹-((u n).ρ t x)⁻¹)
    (hStep : ∀ n, ‖spatialSobolevTraceSize (Gv n) (q n)+spatialSobolevTraceSize (Gc n) (q n)‖ ≤
      (outerLayerFrequency z n)⁻¹)
    (V : ℕ → C(Icc (0:ℝ) T,C₀(Space,Space))) (C : ℕ → C(Icc (0:ℝ) T,C₀(Space,ℝ)))
    (hV : ∀ n t x, V n t x = (u n).v t x) (hC : ∀ n t x, C n t x = ((u n).ρ t x)⁻¹-1)
    (B : ℕ → ℝ → ℝ) (hBI : ∀ n, IntegrableOn (B n) (Ioi 0)) (hB₀ : ∀ n s, 0 ≤ B n s)
    (hSum : Summable (fun n => ∫ s in Ioi (0:ℝ), B n s)) (hBudget : (∑' n, ∫ s in Ioi (0:ℝ), B n s) ≤ b)
    (hV₀ : ∀ t x, ‖V 0 t x‖ ≤ Mv) (hC₀ : ∀ t x, ‖C 0 t x‖ ≤ Mc)
    (hMv : Mv+b ≤ 1) (hMc : Mc+b ≤ 1/3)
    (hDV : ∀ n (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y => (u (n+1)).v t y-(u n).v t y) x‖ ≤ B n ‖x‖)
    (hDC : ∀ n (t : Icc (0:ℝ) T) x,
      ‖fderiv ℝ (fun y => ((u (n+1)).ρ t y)⁻¹-((u n).ρ t y)⁻¹) x‖ ≤ B n ‖x‖)
    (p r : ℕ → Space) (hp : ∀ n, ‖p n‖ = 1) (hr : ∀ n, ‖r n‖ = 1) (hpr : ∀ n, ⟪p n,r n⟫ = 0)
    (H E : ℕ → Space →L[ℝ] Space) (hOld : ∀ n, ‖H n‖ ≤ K*outerPeakAmplitude z n)
    (hE : ∀ n, ‖E n‖ ≤ (outerLayerFrequency z (n+1))^(-(1/4):ℝ))
    (hShear : ∀ n, fderiv ℝ ((u (n+2)).v (τ (n+2))) 0 =
      μ • (H n+outerPeakAmplitude z (n+1) • (innerSL ℝ (p n)).smulRight (r n)+E n)),
    ∀ (hμ₁ : μ ≤ 1) (hmq : m ≤ q 0),
      (∀ t ∈ Ico 0 T, ∀ᶠ n in atTop, ∀ x, (u n).v t (-x) = -(u n).v t x) →
      (∀ n (l : List (Fin 3)),
        MemLp (orderedDerivative (l.map axis) ((u n).v 0)) 2 (volume : Measure Space) ∧
        MemLp (orderedDerivative (l.map axis) (fun y => ((u n).ρ 0 y)⁻¹-1)) 2 (volume : Measure Space)) →
      ∀ (S₀ : List Space → HilbertSpatialL2 Space) (A₀ : List Space → HilbertSpatialL2 ℝ),
        HasSpatialWeakDerivativesTo m S₀ → HasSpatialWeakDerivativesTo m A₀ →
        ((S₀ [] : Space → Space) =ᵐ[volume] (u 0).v 0) →
        ((A₀ [] : Space → ℝ) =ᵐ[volume] fun x => ((u 0).ρ 0 x)⁻¹-1) →
        let Sv (w : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (S₀ w)
        let Sc (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (A₀ w)
        ∃ (w e U : Flow) (R : ℝ), SolvesOn w T ∧ EndpointState w T ∧ OriginBlowup w T ∧
          (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (u n).v t x) atTop (𝓝 (w.v t x)) ∧
            Tendsto (fun n => (u n).ρ t x) atTop (𝓝 (w.ρ t x))) ∧
          8*(1+3*T) < R ∧ SolvesOn e (2*T) ∧ e.trace = Gluing.compactExteriorData R w.trace ∧
          (∀ t ∈ Icc 0 (2*T), ∀ x, ‖e.v t x‖+‖(e.ρ t x)⁻¹-1‖ ≤ μ^2) ∧
          U = Gluing.join w e (R/2) ∧ U.trace = Gluing.compactReferenceData R w.trace ∧ SolvesOn U T ∧
          InitialDataConditions U.trace ∧ dataSize m U.trace ≤ ENNReal.ofReal
            (Binit*(‖spatialSobolevTraceSize Sv m‖+‖spatialSobolevTraceSize Sc m‖+4*(outerLayerFrequency z 0)⁻¹)+μ^2/2) ∧
          U.SobolevRegularity m T ∧ EndpointState U T ∧ OriginBlowup U T ∧
          MaximalFrom U U.trace T ∧ GradientBlowup U T ∧
          (∀ t, curl (U.v t) 0 = curl (w.v t) 0) ∧ curl U.trace.v 0 ≠ 0 ∧
          (∀ᶠ n in atTop, μ*outerPeakAmplitude z (n+1)/4 ≤ ‖curl (U.v (τ (n+2))) 0‖) ∧
          ∀ t ∈ Ico 0 T, ∀ x, ‖U.v t x‖ ≤ max (Mv+b) (μ^2) ∧
            ‖(U.ρ t x)⁻¹-1‖ ≤ max (Mc+b) (μ^2) := by
  obtain ⟨Binit,hBinit,transfer⟩ := exists_initial_reference_fourier_budget_from_seed m hm
  refine ⟨Binit,hBinit,?_⟩
  intro z μ T Mv Mc b K hz hμ hT u S τ hS hu hτ hWindow hTime q hq hqTop hq₀ Gv Gc hvD hcD hvRep hcRep hStep
    V C hV hC B hBI hB₀ hSum hBudget hV₀ hC₀ hMv hMc hDV hDC p r hp hr hpr H E hOld hE hShear
    hμ₁ hmq hOdd hStage S₀ A₀ hSeedV hSeedC hSeedV₀ hSeedC₀ Sv Sc
  obtain ⟨w,hw,_,hPeak,_,hEnd,hLim,hRetained,hCurves⟩ := exists_referenceFlow_from_exact_layers hz hμ hT u S τ hS hu
    hτ hWindow hTime q hq hqTop hq₀ Gv Gc hvD hcD hvRep hcRep hStep V C hV hC B hBI hB₀ hSum hBudget
    hV₀ hC₀ hMv hMc hDV hDC p r hp hr hpr H E hOld hE hShear
  have hCenter := center_velocity_eq_zero_of_odd_layers u hOdd (fun t ht => (hLim t ht 0).1)
  have hVort := hw.initial_curl_ne_zero_of_center_blowup hCenter hPeak
  have hCover (a : ℝ) (ha : a ∈ Ico 0 T) : ∃ n, a < τ n := (hTime.eventually (Ioi_mem_nhds ha.2)).exists
  have hZero : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  obtain ⟨hReg,hJets⟩ := outer_initial_sobolev_of_physical_limit hz u S τ hτ hu
    (fun j n _ => (hWindow j).2.trans (hS n)) hCover q hq hqTop Gv Gc hvD hcD hvRep hcRep hStep
    hT (fun n => (hWindow n).1) hStage w hw hEnd (hLim 0 hZero)
  have hSmooth (v : Flow) {T' : ℝ} (h : SolvesOn v T') : ContDiff ℝ ∞ (v.v 0) ∧
      ContDiff ℝ ∞ (fun y => (v.ρ 0 y)⁻¹-1) := by
    have hj : ContDiff ℝ ∞ (fun y : Space => flowSoundField v (0,y)) :=
      (flowSoundField_contDiffOn h).comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨⟨le_rfl,h.positiveTime⟩,trivial⟩)
    exact ⟨(WithLp.sndL 2 ℝ ℝ Space).contDiff.comp hj,(WithLp.fstL 2 ℝ ℝ Space).contDiff.comp hj⟩
  let t₀ := leftEndpoint hT.le
  have hRange (x : Space) : 1+((w.ρ 0 x)⁻¹-1) ∈ Icc (2:ℝ)⁻¹ 2 := by
    obtain ⟨_,p,hRep,hRange'⟩ := hEnd
    have h := (hRange' t₀ x).2
    rw [(hRep t₀ hT x).2,sub_add_cancel] at h
    change (1:ℝ)/2 ≤ w.ρ 0 x ∧ w.ρ 0 x ≤ 3/2 at h
    have hpos := hw.positiveRho 0 hZero x
    rw [show 1+((w.ρ 0 x)⁻¹-1) = (w.ρ 0 x)⁻¹ by ring]
    constructor
    · exact (inv_le_inv₀ (by norm_num : (0:ℝ)<2) hpos).2 (h.2.trans (by norm_num))
    · exact (inv_le_comm₀ hpos zero_lt_two).2 (by simpa only [one_div] using h.1)
  let t (n : ℕ) := leftEndpoint (hWindow n).1
  have hReps (n : ℕ) :
      ((Gv n [] (t n) : Space → Space) =ᵐ[volume] fun x => (u (n+1)).v 0 x-(u n).v 0 x) ∧
      ((Gc n [] (t n) : Space → ℝ) =ᵐ[volume] fun x => (((u (n+1)).ρ 0 x)⁻¹-1)-(((u n).ρ 0 x)⁻¹-1)) := by
    refine ⟨hvRep n (t n),?_⟩
    filter_upwards [hcRep n (t n)] with y h
    rw [h]
    change ((u (n+1)).ρ 0 y)⁻¹-((u n).ρ 0 y)⁻¹ = _
    ring
  obtain ⟨U₀,G,p₀,g,hU₀,hG,hp₀,hg,hFourier⟩ := transfer hz τ (fun n => (hWindow n).1) q hq hqTop hmq
    (fun n => (u n).v 0) (fun n y => ((u n).ρ 0 y)⁻¹-1) (fun n => (hSmooth _ (hu n)).1)
    (fun n => (hSmooth _ (hu n)).2) hStage Gv Gc (fun n => ⟨hvD n _,hcD n _⟩) hReps hStep
    S₀ A₀ hSeedV hSeedC hSeedV₀ hSeedC₀ w.trace.v (fun y => (w.trace.ρ y)⁻¹-1)
    (hSmooth w hw).1 (hSmooth w hw).2 hRange hJets
  have hp₀' : (p₀ : Space → ℂ) =ᵐ[volume] fun y => ((w.trace.ρ y-1 : ℝ) : ℂ) := by
    filter_upwards [hp₀] with y h
    rw [show 1+((w.trace.ρ y)⁻¹-1) = (w.trace.ρ y)⁻¹ by ring,inv_inv] at h
    exact h
  have hρ := (hw.smoothRho.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x : Space => (show ((0:ℝ),x) ∈ Ico 0 T ×ˢ (univ : Set Space) from ⟨hZero,trivial⟩))).sub
        (contDiff_const (c := (1:ℝ)))
  have hμsq : μ^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hμ₁) (add_nonneg hμ.le zero_le_one)]
  obtain ⟨R,e,U,hR,he,hTrace,hSmall,hJoin,hData,hSolve,hInit,hSize,hSob,hEndU,hPeakU,hMax,hGrad,hStateU,hOrigin,hVortU,_,_⟩ :=
    Gluing.exists_compact_flow_of_actual_reference (sq_pos_of_pos hμ) hμsq w hw hEnd hPeak hVort
      (hSmooth w hw).1 hρ (fun m => (hReg m).1) (fun m => (hReg m).2) U₀ G p₀ g hU₀ hG hp₀' hg
  refine ⟨w,e,U,R,hw,hEnd,hPeak,hLim,hR,he,hTrace,hSmall,hJoin,hData,hSolve,hInit,
    hSize.trans (ENNReal.ofReal_le_ofReal (add_le_add hFourier le_rfl)),hSob,hEndU,hPeakU,hMax,hGrad,hOrigin,hVortU,?_,?_⟩
  · filter_upwards [hRetained] with n hn
    rw [hOrigin]
    exact hn
  · obtain ⟨vC,cC,ρC,hRep,hCap⟩ := hCurves
    intro t ht x
    let t' : Icc (0:ℝ) T := ⟨t,ht.1,ht.2.le⟩
    obtain ⟨hv',hr'⟩ := hRep t' ht.2 x
    obtain ⟨hInv,hVcap,hCcap,_⟩ := hCap t' x
    have hRho : w.ρ t x = (1+cC t' x)⁻¹ := by linarith only [hr',hInv]
    have hc : ‖(w.ρ t x)⁻¹-1‖ ≤ Mc+b := by
      rw [hRho,inv_inv,add_sub_cancel_left]
      exact hCcap
    exact ⟨(hStateU t ht x).1.trans (max_le_max (hv' ▸ hVcap) le_rfl),
      (hStateU t ht x).2.trans (max_le_max hc le_rfl)⟩

end ChaplyginBlowup.Acoustic
