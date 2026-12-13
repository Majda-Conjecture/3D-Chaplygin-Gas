import ChaplyginBlowup.JacobiCorrectedSpatialTraceC1
import ChaplyginBlowup.JacobiCorrectedSobolevTrace

/-! Turn the material equations of the actual spatial words of one
corrected velocity into a single physical Sobolev trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 8500000 in
theorem exists_sobolevTrace_of_materialWords_contDiffOne {T : ℝ} (hT : 0 < T)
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
    ∀ (n : ℕ) (z D : List Space → SpaceTime → Space) (Z : List Space → TimeL2 T SpatialL2),
    HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ l : List Space, l.length ≤ n → MemLp (z l) 2 μ ∧ MemLp (D l) 2 μ) →
    (∀ l : List Space, l.length ≤ n →
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Z l t x = z l (t,x)) →
    (∀ l : List Space, l.length ≤ n → ∀ φ : 𝓓(slabInterior T,Space),
      (∫ y, ⟪z l y,materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y⟫
        ∂slabVolume T)+(∫ y, ⟪D l y,φ y⟫ ∂slabVolume T) = 0) →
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
    a b ha hρbd n z D Z hZ hL hRep hEq
  have hOne (l : List Space) (hl : l.length ≤ n) :
      ∃ W : Trace T SpatialL2, traceToLp hT.le W = Z l ∧
        ‖W‖ ≤ (Real.sqrt a)⁻¹*(lpNorm (z l) 2 μ/Real.sqrt T+
          Real.sqrt T*lpNorm (fun y => D l y+(γ y/2) • z l y) 2 μ) := by
    obtain ⟨W,hW,hNorm⟩ := eulerianTrace_of_weakMaterialDerivative_contDiffOne hT e
      hXc hYc hYm hρc hwc hY hρ hM hv hDiv hγ hγb hODE hRate hw hPres hMeasure
      ha hρbd (z l) (D l) (hL l hl).1 (hL l hl).2 (hEq l hl)
    refine ⟨W,?_,hNorm⟩
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le W,hW,hRep l hl] with t ht hw₀ hz₀
    rw [ht]
    apply Lp.ext
    filter_upwards [hw₀,hz₀] with x hwx hzx
    exact hwx.trans hzx.symm
  let W (l : List Space) : Trace T SpatialL2 :=
    if hl : l.length ≤ n then (hOne l hl).choose else 0
  have hId (l : List Space) (hl : l.length ≤ n) : traceToLp hT.le (W l) = Z l := by
    simpa only [W,dif_pos hl] using (hOne l hl).choose_spec.1
  have hAll : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t) := by
    intro t l d hl
    apply traceToLp_isSpatialWeakDerivative hT
    rw [hId l hl.le,hId (d::l) (by simpa only [List.length_cons,Nat.succ_le_iff] using hl)]
    exact hZ l d hl
  refine ⟨W,hId,hAll,?_,exists_spatialSobolevTraceSize_fourier n W hAll⟩
  intro l hl
  simpa only [W,dif_pos hl] using (hOne l hl).choose_spec.2

end ChaplyginBlowup.Acoustic
