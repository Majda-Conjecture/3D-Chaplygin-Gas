import ChaplyginBlowup.AcousticActualFiniteFamilySpatialEstimate
import ChaplyginBlowup.AcousticFixedCutoffFamilyMixedLimit
import ChaplyginBlowup.AcousticCutoffKineticTraceLimit
import ChaplyginBlowup.AcousticActualCutoffStrongLimit

/-! The common physical approximations yield the joint mixed bound
on the original array, with no loss depending on its cardinality. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 13000000 in
/-- The original finite-background weak acoustic solutions satisfy
one joint estimate. The constants are chosen before the index set.
Each observation uses the pressure and gradient trace of the same
member, and local energy uses that member's canonical potential. -/
theorem weak_finite_background_family_mixed_acoustic_estimate {cMin cMax ν : ℝ}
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
    let τ := timeMeasure T
    let N (t : Icc (0:ℝ) T) := familyKineticObservation (fun a => P a t) (fun a => Q a t)
    (⨆ t, N t)+localEnergy τ (componentNorm fun a => (U a).size) ≤ ENNReal.ofReal C*
      (N (leftEndpoint hT.le)+(ordinaryNorm τ (familyKinetic F)+sourceNorm τ (familyKinetic W))) := by
  obtain ⟨δ,C,hδ,hC,hActual⟩ := finite_acoustic_actual_family_cutoff_spatial_estimate h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T hT c v U F W B hP hΨ hU hF hW hp hq hFO hWA mc hc hv hS hb ho hDt hDx hm hn hSmall
    P Ψ Q hHom hPt hΨt hQt τ N
  let t₀ := leftEndpoint hT.le
  let O := ordinaryNorm τ (familyKinetic F)
  let J := sourceNorm τ (familyKinetic W)
  let K := ENNReal.ofReal C
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hActual' (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤) :=
    hActual hT hP hΨ hU hF hW hp hq hFO hWA mc hc hv hS hb ho hDt hDx hm hn hSmall
      P Ψ Q hHom hPt hΨt hQt hε hε' hε hε'
  have hCutL (a : A) := (hU a).spatialCut_l2_error_zero (hp a) (hq a)
  have hTolerance (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤) :
      (⨆ t, N t)+localEnergy τ (componentNorm fun a => (U a).size) ≤ K*(N t₀+((O+ε+ε)+(J+ε+ε))) := by
    let M := (O+ε+ε)+(J+ε+ε)
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hActual' ε hε hε')
    let m (n : ℕ) := n+N₀
    have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n N₀) tendsto_id
    choose Pc Ψc Qc hData using fun n : ℕ => hN₀ (m n) (by dsimp [m]; omega)
    let R (n : ℕ) := (2:ℝ)^(m n)
    let V (n : ℕ) (a : A) := (U a).spatialCut (R n)
    have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
    let Ec (n : ℕ) (t : Icc (0:ℝ) T) :=
      familyKineticObservation (fun a => Pc n a t) (fun a => Qc n a t)
    have hBound (n : ℕ) : (⨆ t, Ec n t)+localEnergy τ (componentNorm fun a => (V n a).size) ≤
        K*(Ec n t₀+M) := by
      obtain ⟨hPc,hΨc,_,hSupport,hPL,hQL,hObs,hCost⟩ := hData n
      exact family_cutoff_mixed_estimate_of_spatial_approximation hT.le (hR n) hU hp hq
        (Pc n) (Ψc n) (Qc n) hPc hΨc hSupport hPL hQL hObs K M hK hCost
    have hRep (n : ℕ) (a : A) := cutoff_kineticTrace_eq_at_all_times hT (hR n) (P a) (Ψ a) (Q a) (Pc n a) (Qc n a)
      (hPt a) (hΨt a) (hQt a) ((hData n).1 a) ((hData n).2.2.1 a)
    have hE (t : Icc (0:ℝ) T) : Tendsto (fun n => Ec n t) atTop (𝓝 (N t)) := by
      have hRepLim (a : A) := dyadicCutoff_kinetic_representatives_tendsto (P a t) (Ψ a t) (Q a t) (hHom a t)
        (fun n => Pc n a t) (fun n => Qc n a t) m hm (fun n => (hRep n a t).1) (fun n => (hRep n a t).2)
      exact familyKineticObservation_tendsto (fun a => (hRepLim a).1) (fun a => (hRepLim a).2)
    have hP₀ (a : A) := (hCutL a).1.comp hm
    have hQ₀ (a : A) := (hCutL a).2.1.comp hm
    have hR₀ (a : A) := (hCutL a).2.2.comp hm
    have hV (n : ℕ) (a : A) : (V n a).Sobolev τ := (hU a).spatialCut_preserves (hR n)
    have hRhs : Tendsto (fun n => K*(Ec n t₀+M)) atTop (𝓝 (K*(N t₀+M))) :=
      ((ENNReal.continuous_const_mul hK).tendsto _).comp ((hE t₀).add tendsto_const_nhds)
    have hU' (a : A) : (U a).Sobolev ((volume : Measure ℝ).restrict (Icc 0 T)) := by
      simpa only [timeMeasure,restrict_Ioc_eq_restrict_Icc] using hU a
    simp only [τ,timeMeasure,restrict_Ioc_eq_restrict_Icc] at hV hP₀ hQ₀ hR₀ hBound ⊢
    exact family_mixed_bound_of_observation_l2_errors U V N Ec _ hU' hV hE hP₀ hQ₀ hR₀
      (Eventually.of_forall hBound) hRhs
  let ε (n : ℕ) := ENNReal.ofReal (1/((n:ℝ)+1))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hO : Tendsto (fun n => O+ε n+ε n) atTop (𝓝 O) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := O)).add hε |>.add hε
  have hJ : Tendsto (fun n => J+ε n+ε n) atTop (𝓝 J) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := J)).add hε |>.add hε
  have hB : Tendsto (fun n => K*(N t₀+((O+ε n+ε n)+(J+ε n+ε n)))) atTop
      (𝓝 (K*(N t₀+(O+J)))) :=
    ((ENNReal.continuous_const_mul hK).tendsto _).comp (tendsto_const_nhds.add (hO.add hJ))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hB
  exact Eventually.of_forall fun n =>
    hTolerance (ε n) (ENNReal.ofReal_pos.mpr (show 0 < (1:ℝ)/((n:ℝ)+1) by positivity)) ENNReal.ofReal_ne_top

end ChaplyginBlowup.Acoustic
