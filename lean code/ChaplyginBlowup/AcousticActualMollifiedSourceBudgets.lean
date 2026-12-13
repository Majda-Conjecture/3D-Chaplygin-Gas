import ChaplyginBlowup.AcousticActualCutoffSystem
import ChaplyginBlowup.AcousticActualCutoffFluxError
import ChaplyginBlowup.AcousticActualCutoffSourceSupport
import ChaplyginBlowup.AcousticActualCutoffBudgetLimit
import ChaplyginBlowup.AcousticSpatialMollifiedSourceLimit

/-! The original two source budgets pass through the physical truncation
and then through actual spatial smoothing on the same closed time slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 4300000 in
/-- Choose a large physical cutoff and then a fine spatial smoothing.
The ordinary part retains the actual pressure-flux divergence and the
potential-flux gradient. The annular part comes from the original
annular source alone. Both budgets have unit leading coefficients. -/
theorem eventually_actual_cutoff_spatiallyMollify_source_costs {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {U F W : Variables ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hP : WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) (F.p+W.p))
    (hΨ : WeakBalanceOn (Ioo 0 T) U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+(F.potential+W.potential) z))
    (hU : U.Sobolev (timeMeasure T)) (hF : F.Sobolev (timeMeasure T)) (hW : W.Sobolev (timeMeasure T))
    (hp : MemLp U.p 2 ((timeMeasure T).prod volume)) (hq : MemLp U.q 2 ((timeMeasure T).prod volume))
    (hFO : ordinaryNorm (timeMeasure T) F.kinetic ≠ ⊤) (hWA : sourceNorm (timeMeasure T) W.kinetic ≠ ⊤)
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hn : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hA : ∀ t ∈ Icc 0 T, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ⊤ (volume : Measure Space))
    (hS : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x)))
    (hCoeff : ∀ᵐ t ∂timeMeasure T, ∀ x : Space,
      DifferentiableAt ℝ c (t,x) ∧ c (t,x) ≠ 0 ∧ DifferentiableAt ℝ (fun y => v (t,y)) x ∧
      |(c (t,x))⁻¹| ≤ L ∧ ‖v (t,x)‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => (c (t,y))⁻¹) x‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L)
    {ε η : ℝ≥0∞} (hε : 0 < ε) (hε' : ε ≠ ⊤) (hη : 0 < η) :
    let τ := timeMeasure T
    let J (n : ℕ) (X : Variables ℝ) : Variables ℝ :=
      ⟨spatiallyMollify n X.p,spatiallyMollify n X.q,spatiallyMollify n X.potential⟩
    ∀ᶠ N : ℕ in atTop,
      let R : ℝ := (2:ℝ)^N
      let χ := outerCutoff R
      let P := U.spatialCut R
      let O : Variables ℝ := ⟨cutPressureSourceOfWeakGradient χ c U F.p v,
        fun z => (F.spatialCut R).q z+weakPotentialCutGradient χ U v z,
        cutPotentialSource χ U.potential F.potential v⟩
      let Z := W.spatialCut R
      (∀ᵐ t ∂τ, LocallyIntegrable (fun x => P.kineticPair (t,x)) volume ∧
        LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (P.kineticPair (t,x))) volume) ∧
      ∃ E : ℕ → Variables ℝ,
        (∀ n, (J n O+E n).Sobolev τ ∧ (J n Z).Sobolev τ) ∧
        (∀ n, ∀ᵐ t ∂τ,
          let C (x : Space) := (physicalSpatialFluxError n c v P (t,x)).fst
          let D (x : Space) := (physicalSpatialFluxError n c v P (t,x)).snd
          ∀ᵐ x ∂volume, (E n).p (t,x) = divergence D x ∧
            (E n).q (t,x) = gradient C x ∧ (E n).potential (t,x) = C x) ∧
        (∀ᶠ n : ℕ in atTop,
          ordinaryNorm τ (J n O+E n).kinetic ≤ ordinaryNorm τ F.kinetic+ε+η ∧
          sourceNorm τ (J n Z).kinetic ≤ sourceNorm τ W.kinetic+ε+η) := by
  intro τ J
  let R (N : ℕ) := (2:ℝ)^N
  let χ (N : ℕ) := outerCutoff (R N)
  let O (N : ℕ) : Variables ℝ := ⟨cutPressureSourceOfWeakGradient (χ N) c U F.p v,
    fun z => (F.spatialCut (R N)).q z+weakPotentialCutGradient (χ N) U v z,
    cutPotentialSource (χ N) U.potential F.potential v⟩
  have hR (N : ℕ) : 0 < R N := by dsimp [R]; positivity
  have hO (N : ℕ) : (O N).Sobolev τ := by
    obtain ⟨_,_,_,_,_,_,_,hGi,_,_,_⟩ := weak_acoustic_cut_mixed_sources_of_original_norms hT hP hΨ hU hF hW
      hp hq hFO hWA hc hn hv.continuousOn (outerCutoff_smooth (R N)) (outerCutoff_compact (hR N))
    exact canonical_actual_ordinary_cutoff_source hT hU hF hv (hS.mono fun _ ht => ht.2) (hR N) hGi.1
  have hCut := eventually_actual_cutoff_source_costs hT.le hL hF hW (hU.size_memLp hp hq) hCoeff hFO hWA hO ε hε
  filter_upwards [hCut] with N hN
  intro r X P A Z
  have hZ : Z.Sobolev τ := hW.spatialCut_preserves (hR N)
  have hA₀ : A.Sobolev τ := hO N
  have hO₀ : ordinaryNorm τ A.kinetic ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hFO,hε'⟩) hN.1
  have hW₀ : sourceNorm τ Z.kinetic ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hWA,hε'⟩) hN.2
  have hK : IsCompact (tsupport X) := (outerCutoff_compact (hR N)).isCompact
  have hAS : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ tsupport X → A.potential (t,x) = 0 :=
    Eventually.of_forall fun t => Eventually.of_forall fun x hx => (actual_cutoffSource_potentials_supported F W U v t x hx).1
  have hZS : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ tsupport X → Z.potential (t,x) = 0 :=
    Eventually.of_forall fun t => Eventually.of_forall fun x hx => (actual_cutoffSource_potentials_supported F W U v t x hx).2
  obtain ⟨hLoc,E,hE,hEL,hEq⟩ := exists_spatialCut_actualFluxError hT (hR N) hc
    (fun z hz => hn z.1 hz.1 z.2) hv hA hS hU hp hq
  have h0 := eventually_spatiallyMollify_source_costs measurableSet_Ioc hK
    hA₀ hZ hE hAS hZS hO₀ hW₀ hEL η hη
  refine ⟨hLoc,E,fun n => ⟨(hA₀.spatiallyMollify_compact_potential hK hAS n).add (hE n),
    hZ.spatiallyMollify_compact_potential hK hZS n⟩,hEq,?_⟩
  filter_upwards [h0] with n h
  exact ⟨h.1.trans (add_le_add_left hN.1 η),h.2.trans (add_le_add_left hN.2 η)⟩

end ChaplyginBlowup.Acoustic
