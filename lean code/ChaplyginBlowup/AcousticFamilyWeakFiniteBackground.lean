import ChaplyginBlowup.AcousticFiniteWeakFamilyMixedEstimate
import ChaplyginBlowup.AcousticOriginalKineticTraceRepresentatives

/-! Read the finite-background array estimate directly on the original
kinetic curve used in the ordered-energy argument. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz TimeSobolev

set_option maxHeartbeats 2000000 in
/-- Apply the common physical estimate to the given kinetic trace on
its closed slab, also allowing the zero-length initial prefix. -/
theorem weak_family_energy_mixed_estimate_finite_background {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T : ℝ}, 0 ≤ T →
      ∀ (U F Z : A → Variables ℝ) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
        {B : ℝ → ℝ} {E : A → ℝ → EnergySpace},
      (∀ i, (U i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, (F i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, (Z i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, ContinuousOn (E i) (Icc 0 T)) →
      (∀ i t, t ∈ Icc 0 T → (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      Measurable c →
      ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).p
        (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F i).p+(Z i).p)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).potential 0 (fun w =>
        scalarFlux (c w) (v w) ((U i).q w) ((U i).p w) + ((F i).potential+(Z i).potential) w)) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      (⨆ t : Icc 0 T, familyKineticSliceNorm U t) +
        localEnergy (volume.restrict (Icc 0 T)) (componentNorm fun i => (U i).size) ≤
      ENNReal.ofReal C * (familyKineticSliceNorm U 0 +
        (ordinaryNorm (volume.restrict (Icc 0 T)) (familyKinetic F) +
          sourceNorm (volume.restrict (Icc 0 T)) (familyKinetic Z))) := by
  obtain ⟨δ,C,hδ,hC,hEst⟩ := weak_finite_background_family_mixed_acoustic_estimate h₀ h₁ hν hsub
  let M := max 1 C
  refine ⟨δ,M,hδ,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro A _ _ _ T hT U F Z c v B E hU hF hZ hE hrep mc hc hv hSpatial hP hΨ hcoeff hodd htD hxD hmono hpos henv
  rcases eq_or_lt_of_le hT with rfl | hT'
  · have hzero : (volume : Measure ℝ).restrict (Icc 0 0) = 0 := by
      rw [Measure.restrict_eq_zero, Icc_self]
      simp
    have hM : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left ..)
    rw [hzero]
    simp only [localEnergy,shellL2,sourceNorm,ordinaryNorm,Measure.zero_prod,Measure.restrict_zero,
      eLpNorm_measure_zero,mul_zero,iSup_const,tsum_zero,lintegral_zero_measure,add_zero]
    apply le_trans _ (show familyKineticSliceNorm U 0 ≤ ENNReal.ofReal M * familyKineticSliceNorm U 0 from by
      simpa only [one_mul] using mul_le_mul_left hM (familyKineticSliceNorm U 0))
    apply iSup_le
    intro t
    have ht : (t:ℝ) = 0 := le_antisymm t.property.2 t.property.1
    rw [ht]
  · let τ := (volume : Measure ℝ).restrict (Icc 0 T)
    have hτ : timeMeasure T = τ := restrict_Ioc_eq_restrict_Icc
    let μ := (timeMeasure T).prod (volume : Measure Space)
    have hC₀ : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (le_max_left 1 C))).ne'
    by_cases hOrd : ordinaryNorm τ (familyKinetic F) = ⊤
    · change _ ≤ ENNReal.ofReal M * (_ + (ordinaryNorm τ (familyKinetic F) + _))
      simp [hOrd,hC₀]
    by_cases hAnn : sourceNorm τ (familyKinetic Z) = ⊤
    · change _ ≤ ENNReal.ofReal M * (_ + (_ + sourceNorm τ (familyKinetic Z)))
      simp [hAnn,hC₀]
    have hU' (i : A) : (U i).Sobolev (timeMeasure T) := hτ.symm ▸ hU i
    have hF' (i : A) : (F i).Sobolev (timeMeasure T) := hτ.symm ▸ hF i
    have hZ' (i : A) : (Z i).Sobolev (timeMeasure T) := hτ.symm ▸ hZ i
    let W (i : A) : Trace T EnergySpace :=
      ⟨fun t => E i t, continuousOn_iff_continuous_domRestrict.mp (hE i)⟩
    choose P Ψ Q hHom hPQ hPt hΨt hQt using fun i : A =>
      exists_original_traces_of_sobolev_kineticTrace hT' (U i) (W i) (hU' i)
        (fun t => hrep i t t.property)
    let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
    have hPair (i : A) : MemLp (U i).kineticPair 2 μ := by
      have hm := (energyCurve_integrable isCompact_Icc (hU i) (hE i) (hrep i)).2
      rw [extend_kineticPair,memLp_indicator_iff_restrict (measurableSet_Icc.prod MeasurableSet.univ)] at hm
      change MemLp (U i).kineticPair 2 (((volume : Measure ℝ).prod (volume : Measure Space)).restrict
        (Icc 0 T ×ˢ (univ : Set Space))) at hm
      rw [← Measure.prod_restrict,Measure.restrict_univ] at hm
      change MemLp (U i).kineticPair 2 (τ.prod volume) at hm
      rwa [← hτ] at hm
    have hp (i : A) : MemLp (U i).p 2 μ := by
      let L := WithLp.fstL 2 ℝ ℝ Space
      exact L.lipschitz.comp_memLp L.map_zero (hPair i)
    have hq (i : A) : MemLp (U i).q 2 μ := by
      let L := WithLp.sndL 2 ℝ ℝ Space
      exact L.lipschitz.comp_memLp L.map_zero (hPair i)
    have hTae : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
      rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have hObs (t : Icc (0:ℝ) T) :
        familyKineticSliceNorm U t = familyKineticObservation (fun i => P i t) (fun i => Q i t) :=
      familyKineticSliceNorm_eq_of_representatives U t _ _ (fun i => (hPQ i t).1) (fun i => (hPQ i t).2)
    have hOfin : ordinaryNorm (timeMeasure T) (familyKinetic F) ≠ ⊤ := by rwa [hτ]
    have hZfin : sourceNorm (timeMeasure T) (familyKinetic Z) ≠ ⊤ := by rwa [hτ]
    let N (t : Icc (0:ℝ) T) := familyKineticObservation (fun i => P i t) (fun i => Q i t)
    have hLow₀ : (⨆ t, N t)+localEnergy (timeMeasure T) (componentNorm fun i => (U i).size) ≤
        ENNReal.ofReal C*(N (leftEndpoint hT'.le)+
          (ordinaryNorm (timeMeasure T) (familyKinetic F)+sourceNorm (timeMeasure T) (familyKinetic Z))) :=
      hEst (A := A) (U := U) (F := F) (W := Z) hT' hP hΨ hU' hF' hZ' hp hq
        hOfin hZfin mc hc hv hSpatial hcoeff (hTae.mono hodd) (hTae.mono htD) (hTae.mono hxD)
        hmono hpos henv P Ψ Q hHom hPt hΨt hQt
    rw [hτ] at hLow₀
    have hPeak := iSup_congr hObs
    have hInitial : familyKineticSliceNorm U 0 = N (leftEndpoint hT'.le) := hObs (leftEndpoint hT'.le)
    change (⨆ t : Icc 0 T, familyKineticSliceNorm U t)+
      localEnergy τ (componentNorm fun i => (U i).size) ≤ ENNReal.ofReal M *
        (familyKineticSliceNorm U 0+(ordinaryNorm τ (familyKinetic F)+sourceNorm τ (familyKinetic Z)))
    rw [hPeak,hInitial]
    exact hLow₀.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) _)

end ChaplyginBlowup.Acoustic
