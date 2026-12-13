import ChaplyginBlowup.OuterUniformPeakRetention
import ChaplyginBlowup.OuterSeedFirstTarget
import ChaplyginBlowup.QuantitativeFromCompactSeedBudget

/-! Construct one compact fixed-Mach flow by iterating an admissible finite
history update. No infinite sequence of solutions or limiting lifespan is
supplied by the caller. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace ZeroAtInfty ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxRecDepth 7500 in
set_option maxHeartbeats 6400000 in
/-- The seed and the successor are the nonlinear inputs. Every radial
comparison, old-window norm, frame coefficient, and peak comes from the
chosen successive physical fields. The initial-norm constant precedes μ. -/
theorem eventually_compact_flow_from_finite_updates (m : ℕ) (hm : 0 < m) {D : ℝ} (hD : 0 < D) (K : ℝ) :
    ∃ Kinit : ℝ, 0 < Kinit ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ (History : ℕ → Type*) (layer : ∀ n, History n → ExactOuterLayer μ z n)
        (previous : ∀ n, History (n+1) → History n) (seed : History 0)
        (q : ℕ → ℕ) (cost : ℕ → ℝ) (Mv Mc b : ℝ)
        (S₀ : List Space → HilbertSpatialL2 Space) (A₀ : List Space → HilbertSpatialL2 ℝ),
        let L₀ := layer 0 seed
        L₀.IsManuscriptSeed → Monotone q → Tendsto q atTop atTop → 3 ≤ q 0 → m ≤ q 0 →
        Summable cost → (∑' n, cost n) ≤ b →
        (∀ t ∈ Ico 0 (L₀.target+6*outerSlowWidth z 0/μ), ∀ x, ‖L₀.flow.v t x‖ ≤ Mv) →
        (∀ t ∈ Ico 0 (L₀.target+6*outerSlowWidth z 0/μ), ∀ x, ‖(L₀.flow.ρ t x)⁻¹-1‖ ≤ Mc) →
        Mv+b ≤ 1 → Mc+b ≤ 1/3 →
        HasSpatialWeakDerivativesTo m S₀ → HasSpatialWeakDerivativesTo m A₀ →
        ((S₀ [] : Space → Space) =ᵐ[volume] L₀.flow.v 0) →
        ((A₀ [] : Space → ℝ) =ᵐ[volume] fun x => (L₀.flow.ρ 0 x)⁻¹-1) →
        (∀ n (h : History n), ∃ next : History (n+1), previous n next = h ∧
          Nonempty (ExactOuterLayerUpdate (q n) K (cost n) (layer n h) (layer (n+1) next))) →
        let Sv (w : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (S₀ w)
        let Sc (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (A₀ w)
        ∃ (history : ∀ n, History n) (w U : Flow) (T : ℝ),
          let L (n : ℕ) := layer n (history n)
          history 0 = seed ∧ (∀ n, previous n (history (n+1)) = history n) ∧
          (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (w.v t x)) ∧
            Tendsto (fun n => (L n).flow.ρ t x) atTop (𝓝 (w.ρ t x))) ∧
          0 < T ∧ T ≤ μ⁻¹ ∧ SolvesOn U T ∧ InitialDataConditions U.trace ∧
          dataSize m U.trace ≤ ENNReal.ofReal (Kinit*(‖spatialSobolevTraceSize Sv m‖+
            ‖spatialSobolevTraceSize Sc m‖+4*(outerLayerFrequency z 0)⁻¹)+μ^2/2) ∧
          U.SobolevRegularity m T ∧ EndpointState U T ∧ OriginBlowup U T ∧ MaximalFrom U U.trace T ∧
          GradientBlowup U T ∧ (∀ t, curl (U.v t) 0 = curl (w.v t) 0) ∧ curl U.trace.v 0 ≠ 0 ∧
          (∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (U.v (L (n+1)).target) 0‖) ∧
          (∀ n t, t ∈ Icc 0 (L n).target → ∀ x, ‖curl (w.v t) x-curl ((L n).flow.v t) x‖ ≤ μ^2) ∧
          (L 1).target = outerSlowWidth z 0/μ ∧
          StrictMono (fun n => (L n).target) ∧ Tendsto (fun n => (L n).target) atTop (𝓝 T) ∧
          SolvesOn w T ∧ EndpointState w T ∧ OriginBlowup w T ∧
          (∃ (exterior : Flow) (R : ℝ), 8*(1+3*T) < R ∧ SolvesOn exterior (2*T) ∧
            exterior.trace = Gluing.compactExteriorData R w.trace ∧
            U = Gluing.join w exterior (R/2) ∧ U.trace = Gluing.compactReferenceData R w.trace) ∧
          ∀ t ∈ Ico 0 T, ∀ x, ‖U.v t x‖ ≤ max (Mv+b) (μ^2) ∧
            ‖(U.ρ t x)⁻¹-1‖ ≤ max (Mc+b) (μ^2) := by
  obtain ⟨Kinit,hK,compact⟩ := exists_compact_flow_from_exact_layers m hm
  refine ⟨Kinit,hK,?_⟩
  have hSmall : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Filter.mem_of_superset (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)) Set.Iio_subset_Iic_self)
  filter_upwards [eventually_exists_exact_outer_history hD,eventually_outerHistory_retains_every_peak hD K,
    self_mem_nhdsWithin,hSmall] with μ hBuild hRetain hμ hμ₁
  intro z History layer previous seed q cost Mv Mc b S₀ A₀ L₀ hSeedFrame hq hqTop hq₀ hmq hCosts hBudget hSeedV hSeedC
    hMv hMc hS₀ hA₀ hSrep hArep advance Sv Sc
  obtain ⟨history,T,hSeed,hPrevious,hUpdates,hz,_,hMono,hTend,hT,hLife,_,_,hWindows,_⟩ :=
    hBuild History layer previous seed q K cost hSeedFrame.target advance
  let L (n : ℕ) := layer n (history n)
  let τ (n : ℕ) := (L n).target
  let S (n : ℕ) := τ n+6*outerSlowWidth z n/μ
  let u (n : ℕ) := (L n).flow
  let step (n : ℕ) := Classical.choice (hUpdates n)
  have hS (n : ℕ) : T < S n := (hWindows n).2.2
  have hτ (n : ℕ) : τ n ∈ Ico 0 T := (hWindows n).1
  have hCurves (n : ℕ) : ∃ (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (C : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
      (∀ t x, V t x = (u n).v t x) ∧ ∀ t x, C t x = ((u n).ρ t x)⁻¹-1 := by
    obtain ⟨a,R,M,ha,hR,hW⟩ := (L n).weighted
    exact exists_state_curves_of_weighted_stage (L n).solves (hS n) ha hR
      (M := M) (fun t ht => hW t ⟨ht.1,ht.2.trans_lt (hS n)⟩)
  choose V C hV hC using hCurves
  let B (n : ℕ) := (step n).envelope
  have hRad (n : ℕ) : 0 ≤ ∫ r in Ioi (0:ℝ), B n r :=
    integral_nonneg (step n).nonnegative
  have hCost (n : ℕ) : (∫ r in Ioi (0:ℝ), B n r) ≤ cost n := (step n).radialBudget
  have hSum := Summable.of_nonneg_of_le hRad hCost hCosts
  have hLayer₀ : L 0 = L₀ := congrArg (layer 0) hSeed
  have hFrame : (L 0).IsManuscriptSeed := hLayer₀.symm ▸ hSeedFrame
  have hFirst := (step 0).first_physical_target hFrame (zero_lt_two.trans_le hz)
  have hSeedTime (t : Icc (0:ℝ) T) : (t:ℝ) ∈ Ico 0 (L₀.target+6*outerSlowWidth z 0/μ) := by
    rw [← hLayer₀]
    exact ⟨t.property.1,t.property.2.trans_lt (hS 0)⟩
  have hV₀ (t : Icc (0:ℝ) T) (x : Space) : ‖V 0 t x‖ ≤ Mv := by
    rw [hV]
    change ‖(L 0).flow.v t x‖ ≤ Mv
    rw [hLayer₀]
    exact hSeedV t (hSeedTime t) x
  have hC₀ (t : Icc (0:ℝ) T) (x : Space) : ‖C 0 t x‖ ≤ Mc := by
    rw [hC]
    change ‖((L 0).flow.ρ t x)⁻¹-1‖ ≤ Mc
    rw [hLayer₀]
    exact hSeedC t (hSeedTime t) x
  have hSeedRepV : ((S₀ [] : Space → Space) =ᵐ[volume] (u 0).v 0) := by
    change (S₀ [] : Space → Space) =ᵐ[volume] (L 0).flow.v 0
    rwa [hLayer₀]
  have hSeedRepC : ((A₀ [] : Space → ℝ) =ᵐ[volume] fun x => ((u 0).ρ 0 x)⁻¹-1) := by
    change (A₀ [] : Space → ℝ) =ᵐ[volume] fun x => ((L 0).flow.ρ 0 x)⁻¹-1
    rwa [hLayer₀]
  choose E hOld hError hPeak using (fun n : ℕ => (step (n+1)).peak)
  obtain ⟨w,exterior,U,R,hw,hwEnd,hwBlow,hLim,hR,he,heTrace,_,hJoin,hCut,hSol,hData,hSize,hSob,hEnd,hBlow,hMax,hGrad,hAt,hInitial,_,hBound⟩ :=
    compact hz hμ hT u S τ hS (fun n => (L n).solves) hMono.monotone hτ hTend q hq hqTop hq₀
      (fun n => (step n).velocity) (fun n => (step n).sound)
      (fun n => (step n).velocitySpatial) (fun n => (step n).soundSpatial)
      (fun n => (step n).velocityRep) (fun n => (step n).soundRep) (fun n => (step n).historyBound)
      V C hV hC B (fun n => (step n).integrable) (fun n => (step n).nonnegative) hSum
      ((hSum.tsum_le_tsum hCost hCosts).trans hBudget) hV₀ hC₀ hMv hMc
      (fun n t x => (le_add_of_nonneg_right (norm_nonneg _)).trans
        ((step n).radialGradient t ⟨t.property.1,t.property.2.trans_lt (hS (n+1))⟩ x))
      (fun n t x => (le_add_of_nonneg_left (norm_nonneg _)).trans
        ((step n).radialGradient t ⟨t.property.1,t.property.2.trans_lt (hS (n+1))⟩ x))
      (fun n => (L (n+2)).normal) (fun n => (L (n+2)).amplitudeDirection)
      (fun n => (L (n+2)).normalUnit) (fun n => (L (n+2)).amplitudeUnit)
      (fun n => (L (n+2)).perpendicular) (fun n => (L (n+2)).parentGradient) E hOld hError hPeak
      hμ₁ hmq (fun t ht => Filter.Eventually.of_forall fun n => (L n).odd t ⟨ht.1,ht.2.trans (hS n)⟩)
      (fun n => (L n).initialRegularity) S₀ A₀ hS₀ hA₀ hSeedRepV hSeedRepC
  obtain ⟨hCurl,hPeaks⟩ := hRetain L q cost hq hqTop hq₀ step hS hMono.monotone hτ hTend w
    (fun t ht x => (hLim t ht x).1)
  have hPeaksU (n : ℕ) : μ*outerShearSize z (n+1)/4 ≤ ‖curl (U.v (L (n+1)).target) 0‖ := by
    rw [hAt]
    exact hPeaks n
  exact ⟨history,w,U,T,hSeed,hPrevious,hLim,hT,hLife,hSol,hData,hSize,hSob,hEnd,hBlow,hMax,hGrad,
    hAt,hInitial,hPeaksU,hCurl,hFirst,hMono,hTend,hw,hwEnd,hwBlow,
    ⟨exterior,R,hR,he,heTrace,hJoin,hCut⟩,hBound⟩

end ChaplyginBlowup.Acoustic
