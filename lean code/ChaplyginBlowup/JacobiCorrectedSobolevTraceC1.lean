import ChaplyginBlowup.JacobiFiniteSpatialCoefficientWords
import ChaplyginBlowup.JacobiCorrectedTransportCommutatorC1
import ChaplyginBlowup.JacobiSobolevTraceFromMaterialWordsC1

/-! The original differentiated material equation and the same
flow return the closed-slab trace for the corrected velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

private theorem componentSlabDerivative_of_slices {T : ℝ} {e : Space} {r s : SpaceTime → Space}
    {R S : TimeL2 T SpatialL2} (hr : MemLp r 2 (slabVolume T)) (hs : MemLp s 2 (slabVolume T))
    (hR : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), R t x = r (t,x))
    (hS : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), S t x = s (t,x))
    (hD : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (R t) (S t)) (i : Fin 3) :
    IsSlabWeakSpatialDerivative (Ioo 0 T) e (fun y => r y i) (fun y => s y i) := by
  let _ : IsLocallyFiniteMeasure (slabVolume T) := by
    unfold slabVolume
    infer_instance
  let p : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  let A := p.compLpL 2 (volume : Measure Space)
  have loc (f : SpaceTime → Space) (hf : MemLp f 2 (slabVolume T)) :
      LocallyIntegrableOn (fun y => f y i) (Prod.fst ⁻¹' Ioo 0 T) volume := by
    have hm : MemLp (fun y => f y i) 2 (slabVolume T) := p.lipschitz.comp_memLp p.map_zero hf
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    apply (hm.locallyIntegrable (by norm_num)).mono_measure
    change (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' Ioo 0 T) ≤
      (volume : Measure SpaceTime).restrict (Ioo 0 T ×ˢ (univ : Set Space))
    have incl : (Prod.fst ⁻¹' Ioo 0 T : Set SpaceTime) ⊆ Ioo 0 T ×ˢ (univ : Set Space) := by
      intro y hy
      exact ⟨hy,mem_univ y.2⟩
    exact Measure.restrict_mono incl (le_refl (volume : Measure SpaceTime))
  apply IsSlabWeakSpatialDerivative.of_slice (f := fun t => A (R t)) (f' := fun t => A (S t))
    measurableSet_Ioo (loc r hr) (loc s hs)
  rw [restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [hR,hS,hD] with t hRt hSt hDt
  refine ⟨hDt.compLpL p,?_,?_⟩
  · filter_upwards [p.coeFn_compLpL (μ := (volume : Measure Space)) (R t),hRt] with x hx hy
    exact hx.trans (congrArg p hy)
  · filter_upwards [p.coeFn_compLpL (μ := (volume : Measure Space)) (S t),hSt] with x hx hy
    exact hx.trans (congrArg p hy)

set_option maxHeartbeats 10500000 in
theorem exists_sobolevTrace_of_correctedMaterialEquation_contDiffOne {T : ℝ} (hT : 0 < T)
    (e : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {ρ : SpaceTime → ℝ} :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := e y.1 y.2
    let Y (y : SpaceTime) := (e y.1).symm y.2
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    ContinuousOn X slab → ContinuousOn Y slab → Measurable Y → ContinuousOn ρ slab →
    ContinuousOn (lagrangianMass X ρ) slab →
    ContDiffOn ℝ 1 Y (slabInterior T) → ContDiffOn ℝ 1 ρ (slabInterior T) →
    ContDiffOn ℝ 1 (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) (slabInterior T) →
    ContinuousOn v (slabInterior T) → ContinuousOn (spatialDivergence v) (slabInterior T) →
    ContinuousOn γ (slabInterior T) → MemLp γ ⊤ μ →
    (∀ (t : I) a, HasDerivWithinAt (fun s => X (s,a)) (v (flowLift X (t,a))) I (t:ℝ)) →
    (∀ (t : I) a, HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (γ (flowLift X (t,a))*lagrangianMass X ρ (t,a)) I (t:ℝ)) →
    (∀ y ∈ slab, 0 < lagrangianMass X ρ y) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    (∀ t : I, MeasurePreserving (e t)
      (massMeasure (fun x => lagrangianMass X ρ (t,x))) (massMeasure (fun x => ρ (t,x)))) →
    ∀ {a b : ℝ}, 0 < a → (∀ y ∈ slab, a ≤ ρ y ∧ ρ y ≤ b) →
    (∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v) (slabInterior T)) →
    (∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (n : ℕ) (z F : List Space → SpaceTime → Space) (Z V : List Space → TimeL2 T SpatialL2),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n V →
    (∀ l : List Space, l.length ≤ n → MemLp (z l) 2 μ ∧ MemLp (F l) 2 μ) →
    (∀ l : List Space, l.length ≤ n →
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Z l t x = z l (t,x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), V l t x = F l (t,x))) →
    (∀ i : Fin 3, WeakBalanceOn (Ioo 0 T) (fun y => z [] y i) (fun y => -(z [] y i) • v y)
      (fun y => F [] y i+z [] y i*spatialDivergence v y)) →
    let D (l : List Space) (y : SpaceTime) : Space := WithLp.toLp 2 (fun i => F l y i-
      ∑ j : Fin 3, weakSpatialFluxCommutator (fun w => v w j) (fun k w => z (axis j::k) w i) l y)
    (∀ l : List Space, l.length ≤ n → MemLp (D l) 2 μ) →
    ∃ W : List Space → Trace T SpatialL2,
      (∀ l : List Space, l.length ≤ n → traceToLp hT.le (W l) = Z l) ∧
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) ∧
      (∀ l : List Space, l.length ≤ n →
        ‖W l‖ ≤ (Real.sqrt a)⁻¹*(lpNorm (z l) 2 μ / Real.sqrt T+
          Real.sqrt T*lpNorm (fun y => D l y+(γ y/2) • z l y) 2 μ)) ∧
      (let A (i : Fin 3) :=
         (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).compLpL 2 (volume : Measure Space)
       ∃ G : Fin 3 → Trace T Sobolev.SpatialL2,
         (∀ i t, Sobolev.IsWeightedTransform n (A i (W [] t)) (G i t)) ∧
         ∀ t, spatialSobolevTraceSize W n t = Real.sqrt (∑ i, ‖G i t‖^2)) := by
  classical
  intro I slab X Y γ μ hXc hYc hYm hρc hwc hY hρ hM hv hDiv hγ hγb hODE hRate hw hPres hMeasure
    a b ha hρbd hWords hVslice n z F Z V hZ hV hL hRep hEq D hD
  have hInt : (slabInterior T : Set SpaceTime) ⊆ slab :=
    fun y hy => ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hCompare := slabVolume_le_massMeasure (T := T) (ρ := ρ) ha
    ((ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => (hρbd y (hInt hy)).1)
  have volumeLp (f : SpaceTime → Space) (hf : MemLp f 2 μ) : MemLp f 2 (slabVolume T) :=
    (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hCompare
  have hDer (k : List Space) (hk : k.length < n) (d : Space) (i : Fin 3) :
      IsSlabWeakSpatialDerivative (Ioo 0 T) d (fun y => z k y i) (fun y => z (d::k) y i) ∧
      IsSlabWeakSpatialDerivative (Ioo 0 T) d (fun y => F k y i) (fun y => F (d::k) y i) := by
    have hdk : (d::k).length ≤ n := by simpa only [List.length_cons,Nat.succ_le_iff] using hk
    exact And.intro
      (componentSlabDerivative_of_slices (volumeLp _ (hL k hk.le).1) (volumeLp _ (hL _ hdk).1)
        (hRep k hk.le).1 (hRep _ hdk).1 (hZ k d hk) i)
      (componentSlabDerivative_of_slices (volumeLp _ (hL k hk.le).2) (volumeLp _ (hL _ hdk).2)
        (hRep k hk.le).2 (hRep _ hdk).2 (hV k d hk) i)
  obtain ⟨hVword,hDivWord,hDivEq⟩ := physicalDivergence_words_of_C1_spatialWords isOpen_Ioo hWords hVslice
  have hEqWords (l : List Space) (hl : l.length ≤ n) (φ : 𝓓(slabInterior T,Space)) :
      (∫ y, ⟪z l y,materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y⟫ ∂slabVolume T)+
        (∫ y, ⟪D l y,φ y⟫ ∂slabVolume T) = 0 :=
    volume_materialAdjoint_spatialWord_contDiffOne hv
      (fun i k => (hVword i k).mono fun y hy => ⟨hy,mem_univ y.2⟩)
      (fun k => (hDivWord k).mono fun y hy => ⟨hy,mem_univ y.2⟩)
      (fun k y hy => hDivEq k y ⟨hy,mem_univ y.2⟩) z F n hDer hEq l hl
      (volumeLp _ (hL l hl).1) (volumeLp _ (hD l hl)) φ
  exact exists_sobolevTrace_of_materialWords_contDiffOne hT e hXc hYc hYm hρc hwc hY hρ hM hv
    hDiv hγ hγb hODE hRate hw hPres hMeasure ha hρbd n z D Z hZ
    (fun l hl => ⟨(hL l hl).1,hD l hl⟩) (fun l hl => (hRep l hl).1) hEqWords

end ChaplyginBlowup.Acoustic
