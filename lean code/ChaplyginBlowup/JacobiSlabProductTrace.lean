import ChaplyginBlowup.AcousticJacobiBesselTraceJets
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.PiolaJacobiSourceSlices
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.ContinuousSlabCoefficient

/-! This product trace is taken on the same slab multiplier and solution
as the differentiated variational equation. Equality at order zero
identifies all available weak derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7000000 in
theorem exists_orderedSlab_product_traceJets {T : ℝ} (n : ℕ)
    (A : List Space → Trace T (SpatialL2 →L[ℝ] SpatialL2))
    (hd : ∀ t l e, l.length < n → ∀ {u v : SpatialL2},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (A l t u) (A l t v + A (e::l) t u))
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      ∀ t, V [] t = A [] t (U [] t) := by
  let V (l : List Space) : Trace T SpatialL2 :=
    ⟨fun t => spatialWeakOrderedProduct (fun j => A j t) (fun j => U j t) l,
      continuous_spatialWeakOrderedProduct A U l⟩
  have hV (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo n (fun l => V l t) := by
    intro l e hl
    change IsSpatialWeakDerivative e (spatialWeakOrderedProduct (fun j => A j t) (fun j => U j t) l)
      (spatialWeakOrderedProduct (fun j => A j t) (fun j => U j t) (e::l))
    apply orderedJetProduct_weakDerivative (fun j => A j t) (fun j => U j t) l e e
    intro pair hp
    have hLen := derivativePartitions_length hp
    rw [add_comm]
    exact hd t pair.1 e (by omega) (hU t pair.2 e (by omega))
  have hNil (t : Icc (0:ℝ) T) : V [] t = A [] t (U [] t) :=
    spatialWeakOrderedProduct_nil (fun j => A j t) (fun j => U j t)
  exact ⟨V,hV,hNil⟩

set_option maxHeartbeats 6500000 in
theorem hasSpatialWeakDerivativesTo_slabTrace {T : ℝ} (hT : 0 ≤ T)
    (n : ℕ) (V : List Space → Trace T SpatialL2)
    (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) :
    HasSpatialWeakDerivativesTo n (fun l => slabSpatialSlices T (traceToLp hT (V l))) := by
  intro l d hl
  apply isSpatialWeakDerivative_slabSpatialSlices
  filter_upwards [traceToLp_ae hT (V l),traceToLp_ae hT (V (d::l))] with t h₁ h₂
  change traceToLp hT (V l) t = V l (projIcc 0 T hT t) at h₁
  change traceToLp hT (V (d::l)) t = V (d::l) (projIcc 0 T hT t) at h₂
  change IsSpatialWeakDerivative d (traceToLp hT (V l) t) (traceToLp hT (V (d::l)) t)
  rw [h₁,h₂]
  exact hV _ l d hl

set_option maxHeartbeats 12500000 in
theorem exists_jacobiSlabProduct_traceJets {T : ℝ} (hT : 0 < T) (n : ℕ)
    {F : SpaceTime → Space →L[ℝ] Space} (M : SlabEndomorphism T) (hM : ActsAsSlabCoefficient M F)
    (A : List Space → Trace T (SpatialL2 →L[ℝ] SpatialL2))
    (hA : ∀ t, ∀ u : SpatialL2, ∀ᵐ a ∂(volume : Measure Space), A [] t u a = F (t,a) (u a))
    (hd : ∀ t l e, l.length < n → ∀ {u v : SpatialL2},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (A l t u) (A l t v + A (e::l) t u))
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (v : List Space → spaceFirstL2 T) (hv : HasSpatialWeakDerivativesTo n v)
    (h₀ : v [] = slabSpatialSlices T (M (traceToLp hT.le (U [])))) :
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ l : List Space, l.length ≤ n → slabSpatialSlices T (traceToLp hT.le (V l)) = v l) ∧
      (∀ t, V [] t = A [] t (U [] t)) := by
  obtain ⟨V,hV,hNil⟩ := exists_orderedSlab_product_traceJets n A hd U hU
  let e := slabSpatialSlices T
  let W (l : List Space) := traceToLp hT.le (V l)
  have hW₀ : W [] = M (traceToLp hT.le (U [])) := by
    let Q := traceToLp hT.le (U [])
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (V []),traceToLp_ae hT.le (U []),
      hM Q,ae_restrict_mem measurableSet_Ioc] with t ht hu hm hmem
    let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self hmem⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change Q t = U [] (projIcc 0 T hT.le t) at hu
    change W [] t = V [] (projIcc 0 T hT.le t) at ht
    change W [] t = (M Q) t
    rw [ht,hs,hNil]
    apply Lp.ext
    filter_upwards [hA s (U [] s),hm] with a ha hb
    rw [ha,hb,hu,hs]
  have hW : HasSpatialWeakDerivativesTo n (fun l => e (W l)) :=
    hasSpatialWeakDerivativesTo_slabTrace hT.le n V hV
  exact ⟨V,hV,fun l hl => hW.eq_of_base hv (by rw [hW₀,h₀]) l hl hl,hNil⟩

end ChaplyginBlowup.Acoustic
