import ChaplyginBlowup.FixedMachFamilyFromFiniteOuterUpdates
import ChaplyginBlowup.OuterUniformPeakRetention
import ChaplyginBlowup.OuterMachDerivativeSchedule
import ChaplyginBlowup.OuterMachRadialCosts
import ChaplyginBlowup.OuterInitialSobolevOfPhysicalLimit
import ChaplyginBlowup.OuterReferenceFromExactLayers
import ChaplyginBlowup.OuterVorticalCompactTransfer
import ChaplyginBlowup.PhysicalStageStateCurves
import ChaplyginBlowup.ReferenceInitialPhysicalFourier

/-! Sections 6.6 and 7.2 on one chosen history of actual layers.
The Sobolev order of the seed and the resulting physical initial data is real. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology ENNReal ZeroAtInfty RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Seed

set_option maxRecDepth 11000 in
set_option maxHeartbeats 24000000 in
theorem eventually_real_reference_from_finite_updates
    {s η D A Krad Kshear Kstate : ℝ} (hs : 0 < s) (hη : 0 < η) (hD : 0 < D)
    (hA : 0 ≤ A) (hRad : 0 < Krad) (hState : 0 ≤ Kstate)
    (m q₀ : ℕ) (hsm : s ≤ (m:ℝ)) (hStart : max 3 m ≤ q₀)
    (costOrder : ℕ → ℝ) (hOrder : ∀ q : ℕ, (q:ℝ) ≤ costOrder q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ h : FiniteOuterConstruction m μ z Krad Kshear Kstate q₀ costOrder,
      let seed := (h.layer 0 h.seed).flow
      ∀ Bv Bc : ℝ, (∀ i : Fin 3, HasNormAtMost s (fun x : Space => seed.v 0 x i) Bv) →
        HasNormAtMost s (fun x : Space => (seed.ρ 0 x)⁻¹-1) Bc →
        3*Bv+Bc ≤ A*μ^(1/(1+η):ℝ) →
      ∃ (history : ∀ n, h.History n) (w : Flow) (T : ℝ),
        let L (n : ℕ) := h.layer n (history n)
        history 0 = h.seed ∧ (∀ n, h.previous n (history (n+1)) = history n) ∧
        (∀ n, Nonempty (ExactOuterLayerUpdate (outerManuscriptDerivativeOrder z q₀ costOrder n)
          Kshear (outerLayerRadialCost Krad z n) (L n) (L (n+1)))) ∧
        StrictMono (fun n => (L n).target) ∧ Tendsto (fun n => (L n).target) atTop (𝓝 T) ∧
        (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (w.v t x)) ∧
          Tendsto (fun n => (L n).flow.ρ t x) atTop (𝓝 (w.ρ t x))) ∧
        (∀ n, μ*outerShearSize z (n+1)/4 ≤ ‖curl (w.v (L (n+1)).target) 0‖) ∧
        SolvesOn w T ∧ EndpointState w T ∧ OriginBlowup w T ∧ curl w.trace.v 0 ≠ 0 ∧ T ≤ μ⁻¹ ∧
        (∀ j, MemLp (iteratedFDeriv ℝ j w.trace.v) 2 (volume : Measure Space)) ∧
        (∀ j, MemLp (iteratedFDeriv ℝ j (fun x => w.trace.ρ x-1)) 2 (volume : Measure Space)) ∧
        ∃ (U G : Fin 3 → Sobolev.SpatialL2) (p g : Sobolev.SpatialL2),
          (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.v x i : ℝ) : ℂ)) ∧
          (∀ i, IsWeightedTransform s (U i) (G i)) ∧
          ((p : Space → ℂ) =ᵐ[volume] fun x => ((w.trace.ρ x-1 : ℝ) : ℂ)) ∧
          IsWeightedTransform s p g ∧
          Real.sqrt (∑ i, ‖G i‖^2)+‖g‖ ≤ B*μ^(1/(1+η):ℝ) := by
  obtain ⟨Cinit,hCinit,readFourier⟩ := exists_reference_initial_fourier_of_actual_stages hs m hsm
  have hPos : 0 < Kstate+1 := add_pos_of_nonneg_of_pos hState zero_lt_one
  let cap := 1/(3*(Kstate+1))
  have hCap : 0 < cap := one_div_pos.mpr (mul_pos (by norm_num) hPos)
  let frequencyFactor : ℝ := 4*((2:ℝ)^m*2)
  have hFactor : 0 < frequencyFactor := by dsimp only [frequencyFactor]; positivity
  have xGrows := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hOne : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one)
  have hSmall : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ cap :=
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds hCap)
  refine ⟨Cinit*(A+1),mul_nonneg (zero_le_one.trans hCinit) (by positivity),?_⟩
  filter_upwards [eventually_exists_exact_outer_history hD,
    eventually_outerManuscriptDerivativeOrder hD q₀ costOrder hOrder,
    eventually_outerLayerRadialCost_mach_budget hD hRad zero_lt_one,
    eventually_outerHistory_retains_every_peak hD Kshear,
    xGrows.eventually (eventually_outerLayerFrequency_initial_budget D (inv_pos.mpr hFactor)),
    self_mem_nhdsWithin,hOne,hSmall] with μ build orders radial retain hTail hμ hμ₁ hμCap
  intro z h seed Bv Bc seedVel seedSound hSeedBudget
  have hμ₀ : 0 < μ := hμ
  let q := outerManuscriptDerivativeOrder z q₀ costOrder
  let cost := outerLayerRadialCost Krad z
  obtain ⟨history,T,hSeed,hPrev,hUpdates,hz,_,hMono,hTime,hT,hLife,_,_,hWindows,_⟩ :=
    build h.History h.layer h.previous h.seed q Kshear cost h.seedFrame.target h.advance
  let L (n : ℕ) := h.layer n (history n)
  let u (n : ℕ) := (L n).flow
  let τ (n : ℕ) := (L n).target
  let S (n : ℕ) := τ n+6*outerSlowWidth z n/μ
  let step (n : ℕ) := Classical.choice (hUpdates n)
  have hq₀ : q₀ ≤ q 0 := (orders.2.2 0).1
  have h3 : 3 ≤ q 0 := ((le_max_left 3 m).trans hStart).trans hq₀
  have hm : m ≤ q 0 := ((le_max_right 3 m).trans hStart).trans hq₀
  have hS (n : ℕ) : T < S n := (hWindows n).2.2
  have hτ (n : ℕ) : τ n ∈ Ico 0 T := (hWindows n).1
  have hOpp (n : ℕ) : SolvesOn (u n) (S n) := (L n).solves
  have hLayer₀ : L 0 = h.layer 0 h.seed := congrArg (h.layer 0) hSeed
  have hCurves (n : ℕ) :
      ∃ (V : C(Icc (0:ℝ) T,C₀(Space,Space))) (C : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
        (∀ t x, V t x = (u n).v t x) ∧ ∀ t x, C t x = ((u n).ρ t x)⁻¹-1 := by
    obtain ⟨a,R,M,ha,hR,hW⟩ := (L n).weighted
    exact exists_state_curves_of_weighted_stage (L n).solves (hS n) ha hR
      (M := M) (fun t ht => hW t ⟨ht.1,ht.2.trans_lt (hS n)⟩)
  choose V C hV hC using hCurves
  let B (n : ℕ) := (step n).envelope
  have hRadNonneg (n : ℕ) : 0 ≤ ∫ r in Ioi (0:ℝ), B n r := integral_nonneg (step n).nonnegative
  have hRadCap (n : ℕ) : (∫ r in Ioi (0:ℝ), B n r) ≤ cost n := (step n).radialBudget
  have hSum := Summable.of_nonneg_of_le hRadNonneg hRadCap radial.1
  have hBudget : (∑' n, ∫ r in Ioi (0:ℝ), B n r) ≤ μ^2 :=
    (hSum.tsum_le_tsum hRadCap radial.1).trans (by simpa only [one_mul] using radial.2.le)
  have hSeedTime (t : Icc (0:ℝ) T) : (t:ℝ) ∈ Ico 0
      ((h.layer 0 h.seed).target+6*outerSlowWidth z 0/μ) := by
    rw [← hLayer₀]
    exact ⟨t.property.1,t.property.2.trans_lt (hS 0)⟩
  have hV₀ (t : Icc (0:ℝ) T) (x : Space) : ‖V 0 t x‖ ≤ Kstate*μ := by
    rw [hV]
    change ‖(L 0).flow.v t x‖ ≤ _
    rw [hLayer₀]
    exact h.seedSpeed t (hSeedTime t) x
  have hC₀ (t : Icc (0:ℝ) T) (x : Space) : ‖C 0 t x‖ ≤ Kstate*μ^2 := by
    rw [hC]
    change ‖((L 0).flow.ρ t x)⁻¹-1‖ ≤ _
    rw [hLayer₀]
    exact h.seedSound t (hSeedTime t) x
  have hProd : (Kstate+1)*μ ≤ 1/3 := by
    have paid := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3) hPos)).mp hμCap
    linarith only [paid]
  have hμSq : μ^2 ≤ μ := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hμ₁ hμ₀.le
  have hVbound : Kstate*μ+μ^2 ≤ 1 := by linarith only [hProd,hμSq]
  have hCbound : Kstate*μ^2+μ^2 ≤ 1/3 := by
    rw [show Kstate*μ^2+μ^2 = (Kstate+1)*μ^2 by ring]
    exact (mul_le_mul_of_nonneg_left hμSq hPos.le).trans hProd
  let Gv (n : ℕ) := (step n).velocity
  let Gc (n : ℕ) := (step n).sound
  have hvD (n : ℕ) (t : Icc (0:ℝ) (τ n)) := (step n).velocitySpatial t
  have hcD (n : ℕ) (t : Icc (0:ℝ) (τ n)) := (step n).soundSpatial t
  have hvRep (n : ℕ) (t : Icc (0:ℝ) (τ n)) := (step n).velocityRep t
  have hcRep (n : ℕ) (t : Icc (0:ℝ) (τ n)) := (step n).soundRep t
  have hStep (n : ℕ) := (step n).historyBound
  choose E hOld hError hPeak using (fun n : ℕ => (step (n+1)).peak)
  obtain ⟨w,hw,_hMax,hBlow,_hGrad,hEnd,hLim,_hPeaks,curves⟩ :=
    exists_referenceFlow_from_exact_layers hz hμ₀ hT u S τ hS hOpp hMono.monotone hτ hTime
      q orders.1 orders.2.1 h3 Gv Gc hvD hcD hvRep hcRep hStep V C hV hC B
      (fun n => (step n).integrable) (fun n => (step n).nonnegative) hSum hBudget
      hV₀ hC₀ hVbound hCbound
      (fun n t x => (le_add_of_nonneg_right (norm_nonneg _)).trans
        ((step n).radialGradient t ⟨t.property.1,t.property.2.trans_lt (hS (n+1))⟩ x))
      (fun n t x => (le_add_of_nonneg_left (norm_nonneg _)).trans
        ((step n).radialGradient t ⟨t.property.1,t.property.2.trans_lt (hS (n+1))⟩ x))
      (fun n => (L (n+2)).normal) (fun n => (L (n+2)).amplitudeDirection)
      (fun n => (L (n+2)).normalUnit) (fun n => (L (n+2)).amplitudeUnit)
      (fun n => (L (n+2)).perpendicular) (fun n => (L (n+2)).parentGradient)
      E hOld hError hPeak
  have hPeaks := (retain L q cost orders.1 orders.2.1 h3 step hS hMono.monotone hτ hTime w
    (fun t ht x => (hLim t ht x).1)).2
  have hOdd (t : ℝ) (ht : t ∈ Ico 0 T) :
      ∀ᶠ n in atTop, ∀ x, (u n).v t (-x) = -(u n).v t x :=
    Eventually.of_forall fun n => (L n).odd t ⟨ht.1,ht.2.trans (hS n)⟩
  have hCenter := center_velocity_eq_zero_of_odd_layers u hOdd (fun t ht => (hLim t ht 0).1)
  have hVort := hw.initial_curl_ne_zero_of_center_blowup hCenter hBlow
  have hCover (t : ℝ) (ht : t ∈ Ico 0 T) : ∃ n, t < τ n :=
    (hTime.eventually (Ioi_mem_nhds ht.2)).exists
  have hZero : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hStage (n : ℕ) (l : List (Fin 3)) := (L n).initialRegularity l
  obtain ⟨hReg,hJets⟩ := outer_initial_sobolev_of_physical_limit hz u S τ hMono.monotone hOpp
    (fun j n _ => (hτ j).2.trans (hS n)) hCover q orders.1 orders.2.1 Gv Gc hvD hcD hvRep hcRep
    hStep hT (fun n => (hτ n).1) hStage w hw hEnd (hLim 0 hZero)
  have hSmooth (v : Flow) {T' : ℝ} (solves : SolvesOn v T') :
      ContDiff ℝ ∞ v.trace.v ∧ ContDiff ℝ ∞ (fun x => (v.trace.ρ x)⁻¹-1) := by
    have jet : ContDiff ℝ ∞ (fun x : Space => flowSoundField v (0,x)) :=
      (flowSoundField_contDiffOn solves).comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨⟨le_rfl,solves.positiveTime⟩,trivial⟩)
    exact ⟨(WithLp.sndL 2 ℝ ℝ Space).contDiff.comp jet,(WithLp.fstL 2 ℝ ℝ Space).contDiff.comp jet⟩
  obtain ⟨_,curvedSound,curvedDensity,readCurves,hCurveBounds⟩ := curves
  let t₀ := leftEndpoint hT.le
  have hSound (x : Space) : ‖(w.trace.ρ x)⁻¹-1‖ ≤ 1/2 := by
    have hDensity : w.trace.ρ x = (1+curvedSound t₀ x)⁻¹ := by
      have read : curvedDensity t₀ x = w.trace.ρ x-1 := (readCurves t₀ hT x).2
      linarith only [read,(hCurveBounds t₀ x).1]
    rw [hDensity,inv_inv,add_sub_cancel_left]
    exact (hCurveBounds t₀ x).2.2.1.trans (hCbound.trans (by norm_num))
  have seedV (i : Fin 3) : HasNormAtMost s (fun x : Space => (u 0).v 0 x i) Bv := by
    change HasNormAtMost s (fun x : Space => (L 0).flow.v 0 x i) Bv
    rw [hLayer₀]
    exact seedVel i
  have seedC : HasNormAtMost s (fun x : Space => ((u 0).ρ 0 x)⁻¹-1) Bc := by
    change HasNormAtMost s (fun x : Space => ((L 0).flow.ρ 0 x)⁻¹-1) Bc
    rw [hLayer₀]
    exact seedSound
  obtain ⟨U,G,p,g,hU,hG,hp,hg,budget⟩ := readFourier hz w u τ (fun n => (hτ n).1)
    q orders.1 orders.2.1 hm Gv Gc
    (fun n => hvD n _) (fun n => hcD n _) (fun n => hvRep n _) (fun n => hcRep n _)
    hStep (fun n => hSmooth (u n) (hOpp n)) (hSmooth w hw).1 (hSmooth w hw).2
    (fun n l => (hStage n l).2) hSound hJets seedV seedC
  have hInverse : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul hμ₀.le,show -1/D*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  rw [hInverse] at hTail
  have hFrequency : frequencyFactor*(outerLayerFrequency z 0)⁻¹ ≤ μ^2 := by
    have hTerm := hTail.1.le_tsum 0 (fun _ _ => inv_nonneg.mpr (Real.exp_pos _).le)
    have h := mul_le_mul_of_nonneg_left (hTerm.trans hTail.2.le) hFactor.le
    rwa [← mul_assoc,mul_inv_cancel₀ hFactor.ne',one_mul] at h
  have hExponent : (1/(1+η):ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+η)).2
    linarith only [hη]
  have square : μ^2 ≤ μ^(1/(1+η):ℝ) := by
    rw [← Real.rpow_natCast μ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hμ₀ hμ₁ hExponent
  refine ⟨history,w,T,hSeed,hPrev,hUpdates,hMono,hTime,hLim,hPeaks,hw,hEnd,hBlow,hVort,hLife,
    (fun j => (hReg j).1),(fun j => (hReg j).2),U,G,p,g,hU,hG,hp,hg,budget.trans ?_⟩
  rw [mul_assoc Cinit (A+1),add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hCinit)
  apply add_le_add hSeedBudget
  exact (show 4*((2:ℝ)^m*(2*(outerLayerFrequency z 0)⁻¹)) = frequencyFactor*(outerLayerFrequency z 0)⁻¹ by
    dsimp only [frequencyFactor]
    ring).le.trans (hFrequency.trans square)

end ChaplyginBlowup.Acoustic
