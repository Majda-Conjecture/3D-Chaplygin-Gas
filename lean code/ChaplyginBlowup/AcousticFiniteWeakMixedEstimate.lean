import ChaplyginBlowup.AcousticActualFiniteSpatialEstimate
import ChaplyginBlowup.AcousticFixedCutoffMixedLimit
import ChaplyginBlowup.AcousticCutoffKineticTraceLimit
import ChaplyginBlowup.AcousticActualCutoffStrongLimit

/-! The mixed estimate on the original finite closed slab, for the
same weak solution, after the actual spatial smoothing and cutoff limits. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 12500000 in
/-- The mixed acoustic estimate on the same finite-background weak
solution. The observed pressure and gradient are the original continuous
kinetic trace, and local energy uses the original canonical potential. -/
theorem weak_finite_background_mixed_acoustic_estimate {cMin cMax ν : ℝ}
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
    let τ := timeMeasure T
    let N (t : Icc (0:ℝ) T) := ‖acousticScalarInsert (P t)+acousticVectorInsert (Q t)‖ₑ
    (⨆ t, N t)+localEnergy τ U.size ≤ ENNReal.ofReal C*
      (N (leftEndpoint hT.le)+(ordinaryNorm τ F.kinetic+sourceNorm τ W.kinetic)) := by
  obtain ⟨δ,C,hδ,hC,hActual⟩ := finite_acoustic_actual_cutoff_spatial_estimate h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT c v U F W B hP hΨ hU hF hW hp hq hFO hWA mc hc hv hS hb ho hDt hDx hm hn hSmall
    P Ψ Q hHom hPt hΨt hQt τ N
  let t₀ := leftEndpoint hT.le
  let O := ordinaryNorm τ F.kinetic
  let A := sourceNorm τ W.kinetic
  let K := ENNReal.ofReal C
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hActual' (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤) :=
    hActual hT hP hΨ hU hF hW hp hq hFO hWA mc hc hv hS hb ho hDt hDx hm hn hSmall
      P Ψ Q hHom hPt hΨt hQt hε hε' hε hε'
  have hCutL := hU.spatialCut_l2_error_zero hp hq
  have hTolerance (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤) :
      (⨆ t, N t)+localEnergy τ U.size ≤ K*(N t₀+((O+ε+ε)+(A+ε+ε))) := by
    let M := (O+ε+ε)+(A+ε+ε)
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hActual' ε hε hε')
    let m (n : ℕ) := n+N₀
    have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n N₀) tendsto_id
    choose Pc Ψc Qc hData using fun n : ℕ => hN₀ (m n) (by dsimp [m]; omega)
    let R (n : ℕ) := (2:ℝ)^(m n)
    let V (n : ℕ) := U.spatialCut (R n)
    have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
    let Ec (n : ℕ) (t : Icc (0:ℝ) T) := ‖acousticScalarInsert (Pc n t)+acousticVectorInsert (Qc n t)‖ₑ
    have hBound (n : ℕ) : (⨆ t, Ec n t)+localEnergy τ (V n).size ≤ K*(Ec n t₀+M) := by
      obtain ⟨_,_,hPc,hΨc,_,hSupport,hPL,hQL,hObs,hCost⟩ := hData n
      exact cutoff_mixed_estimate_of_spatial_approximation hT.le (hR n) hU hp hq
        (Pc n) (Ψc n) (Qc n) hPc hΨc hSupport hPL hQL hObs K M hK hCost
    have hRep (n : ℕ) := cutoff_kineticTrace_eq_at_all_times hT (hR n) P Ψ Q (Pc n) (Qc n)
      hPt hΨt hQt (hData n).2.2.1 (hData n).2.2.2.2.1
    have hE (t : Icc (0:ℝ) T) : Tendsto (fun n => Ec n t) atTop (𝓝 (N t)) := by
      obtain ⟨hP',hQ'⟩ := dyadicCutoff_kinetic_representatives_tendsto (P t) (Ψ t) (Q t) (hHom t)
        (fun n => Pc n t) (fun n => Qc n t) m hm (fun n => (hRep n t).1) (fun n => (hRep n t).2)
      exact (((acousticScalarInsert.continuous.tendsto (P t)).comp hP').add
        ((acousticVectorInsert.continuous.tendsto (Q t)).comp hQ')).enorm
    have hP₀ := hCutL.1.comp hm
    have hQ₀ := hCutL.2.1.comp hm
    have hR₀ := hCutL.2.2.comp hm
    have hV (n : ℕ) : (V n).Sobolev τ := hU.spatialCut_preserves (hR n)
    have hRhs : Tendsto (fun n => K*(Ec n t₀+M)) atTop (𝓝 (K*(N t₀+M))) :=
      ((ENNReal.continuous_const_mul hK).tendsto _).comp ((hE t₀).add tendsto_const_nhds)
    have hU' : U.Sobolev ((volume : Measure ℝ).restrict (Icc 0 T)) := by
      simpa only [timeMeasure,restrict_Ioc_eq_restrict_Icc] using hU
    simp only [τ,timeMeasure,restrict_Ioc_eq_restrict_Icc] at hV hP₀ hQ₀ hR₀ hBound ⊢
    exact mixed_bound_of_observation_l2_errors U V N Ec _ hU' hV hE hP₀ hQ₀ hR₀
      (Eventually.of_forall hBound) hRhs
  let ε (n : ℕ) := ENNReal.ofReal (1/((n:ℝ)+1))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hO : Tendsto (fun n => O+ε n+ε n) atTop (𝓝 O) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := O)).add hε |>.add hε
  have hA : Tendsto (fun n => A+ε n+ε n) atTop (𝓝 A) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := A)).add hε |>.add hε
  have hB : Tendsto (fun n => K*(N t₀+((O+ε n+ε n)+(A+ε n+ε n)))) atTop
      (𝓝 (K*(N t₀+(O+A)))) :=
    ((ENNReal.continuous_const_mul hK).tendsto _).comp (tendsto_const_nhds.add (hO.add hA))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hB
  exact Eventually.of_forall fun n =>
    hTolerance (ε n) (ENNReal.ofReal_pos.mpr (show 0 < (1:ℝ)/((n:ℝ)+1) by positivity)) ENNReal.ofReal_ne_top

end ChaplyginBlowup.Acoustic
