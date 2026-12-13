import ChaplyginBlowup.AcousticActualCutoffSystem
import ChaplyginBlowup.AcousticActualCutoffFluxError
import ChaplyginBlowup.AcousticActualCutoffSourceSupport
import ChaplyginBlowup.AcousticActualFamilyCutoffBudgets
import ChaplyginBlowup.AcousticFamilySpatialSourceBudgets

/-! Retain both original family source norms through the two actual
approximations of the same weak solutions. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 7200000 in
/-- The true cutoff and pure spatial smoothing have one pair of joint
source budgets. Every component of the ordinary corrected source
uses the pressure and potential projections of its actual flux error. -/
theorem eventually_family_actual_cutoff_spatiallyMollify_source_costs {A : Type*} [Fintype A]
    {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {U F W : A → Variables ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hP : ∀ a, WeakBalanceOn (Ioo 0 T) (U a).p
      (fun z => vectorFlux (c z) (v z) ((U a).q z) ((U a).p z)) ((F a).p+(W a).p))
    (hΨ : ∀ a, WeakBalanceOn (Ioo 0 T) (U a).potential 0
      (fun z => scalarFlux (c z) (v z) ((U a).q z) ((U a).p z)+((F a).potential+(W a).potential) z))
    (hU : ∀ a, (U a).Sobolev (timeMeasure T)) (hF : ∀ a, (F a).Sobolev (timeMeasure T))
    (hW : ∀ a, (W a).Sobolev (timeMeasure T))
    (hp : ∀ a, MemLp (U a).p 2 ((timeMeasure T).prod volume))
    (hq : ∀ a, MemLp (U a).q 2 ((timeMeasure T).prod volume))
    (hFO : ordinaryNorm (timeMeasure T) (familyKinetic F) ≠ ⊤)
    (hWA : sourceNorm (timeMeasure T) (familyKinetic W) ≠ ⊤)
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
      let P (a : A) := (U a).spatialCut R
      let O (a : A) : Variables ℝ := ⟨cutPressureSourceOfWeakGradient χ c (U a) (F a).p v,
        fun z => ((F a).spatialCut R).q z+weakPotentialCutGradient χ (U a) v z,
        cutPotentialSource χ (U a).potential (F a).potential v⟩
      let Z (a : A) := (W a).spatialCut R
      (∀ a, (O a).Sobolev τ ∧ (Z a).Sobolev τ) ∧
      (∀ a, ∀ᵐ t ∂τ, LocallyIntegrable (fun x => (P a).kineticPair (t,x)) volume ∧
        LocallyIntegrable (fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) ((P a).kineticPair (t,x))) volume) ∧
      ∃ E : ℕ → A → Variables ℝ,
        (∀ n a, (J n (O a)+E n a).Sobolev τ ∧ (J n (Z a)).Sobolev τ) ∧
        (∀ n a, ∀ᵐ t ∂τ,
          let C (x : Space) := (physicalSpatialFluxError n c v (P a) (t,x)).fst
          let D (x : Space) := (physicalSpatialFluxError n c v (P a) (t,x)).snd
          ∀ᵐ x ∂volume, (E n a).p (t,x) = divergence D x ∧
            (E n a).q (t,x) = gradient C x ∧ (E n a).potential (t,x) = C x) ∧
        (∀ᶠ n : ℕ in atTop,
          ordinaryNorm τ (familyKinetic fun a => J n (O a)+E n a) ≤ ordinaryNorm τ (familyKinetic F)+ε+η ∧
          sourceNorm τ (familyKinetic fun a => J n (Z a)) ≤ sourceNorm τ (familyKinetic W)+ε+η) := by
  intro τ J
  let R (N : ℕ) := (2:ℝ)^N
  let χ (N : ℕ) := outerCutoff (R N)
  let O (N : ℕ) (a : A) : Variables ℝ := ⟨cutPressureSourceOfWeakGradient (χ N) c (U a) (F a).p v,
    fun z => ((F a).spatialCut (R N)).q z+weakPotentialCutGradient (χ N) (U a) v z,
    cutPotentialSource (χ N) (U a).potential (F a).potential v⟩
  have hR (N : ℕ) : 0 < R N := by dsimp [R]; positivity
  have hO (N : ℕ) (a : A) : (O N a).Sobolev τ := by
    have hFo := ne_top_of_le_ne_top hFO (ordinaryNorm_le_componentNorm τ (fun a => (F a).kinetic) a)
    have hWa := ne_top_of_le_ne_top hWA (sourceNorm_le_componentNorm τ (fun a => (W a).kinetic) a)
    obtain ⟨_,_,_,_,_,_,_,hGi,_,_,_⟩ :=
      weak_acoustic_cut_mixed_sources_of_original_norms hT (hP a) (hΨ a) (hU a) (hF a) (hW a)
        (hp a) (hq a) hFo hWa hc hn hv.continuousOn (outerCutoff_smooth (R N)) (outerCutoff_compact (hR N))
    exact canonical_actual_ordinary_cutoff_source hT (hU a) (hF a) hv (hS.mono fun _ ht => ht.2) (hR N) hGi.1
  have hCut := eventually_family_actual_cutoff_source_costs hT.le hL hU hF hW hp hq hFO hWA hCoeff hO ε hε
  filter_upwards [hCut] with N hN
  intro r X P A₀ Z
  have hZ (a : A) : (Z a).Sobolev τ := (hW a).spatialCut_preserves (hR N)
  have hA₀ (a : A) : (A₀ a).Sobolev τ := hO N a
  have hO₀ : ordinaryNorm τ (familyKinetic A₀) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hFO,hε'⟩) hN.1
  have hW₀ : sourceNorm τ (familyKinetic Z) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hWA,hε'⟩) hN.2
  have hK : IsCompact (tsupport X) := (outerCutoff_compact (hR N)).isCompact
  have hAS (a : A) : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ tsupport X → (A₀ a).potential (t,x) = 0 :=
    Eventually.of_forall fun t => Eventually.of_forall fun x hx =>
      (actual_cutoffSource_potentials_supported (F a) (W a) (U a) v t x hx).1
  have hZS (a : A) : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, x ∉ tsupport X → (Z a).potential (t,x) = 0 :=
    Eventually.of_forall fun t => Eventually.of_forall fun x hx =>
      (actual_cutoffSource_potentials_supported (F a) (W a) (U a) v t x hx).2
  choose hLoc E hE hEL hEq using fun a : A => exists_spatialCut_actualFluxError hT (hR N) hc
    (fun z hz => hn z.1 hz.1 z.2) hv hA hS (hU a) (hp a) (hq a)
  have h0 := eventually_family_spatiallyMollify_source_costs measurableSet_Ioc hK
    hA₀ hZ (fun n a => hE a n) hAS hZS hO₀ hW₀ hEL η hη
  refine ⟨fun a => ⟨hA₀ a,hZ a⟩,hLoc,fun n a => E a n,fun n a => ⟨
    ((hA₀ a).spatiallyMollify_compact_potential hK (hAS a) n).add (hE a n),
    (hZ a).spatiallyMollify_compact_potential hK (hZS a) n⟩,fun n a => hEq a n,?_⟩
  filter_upwards [h0] with n h
  exact ⟨h.1.trans (add_le_add_left hN.1 η),h.2.trans (add_le_add_left hN.2 η)⟩

end ChaplyginBlowup.Acoustic
