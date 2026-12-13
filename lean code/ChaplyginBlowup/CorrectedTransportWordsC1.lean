import ChaplyginBlowup.CorrectedTransportWords
import ChaplyginBlowup.JacobiFiniteSpatialCoefficientWords

/-! Spatial transport words of the actual finite-time background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem coefficientWord_memLp_top {T : ℝ} {ρ : SpaceTime → ℝ} {m : ℕ}
    {a : SpaceTime → ℝ} (ha : ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) a)
      (slabInterior T))
    (hCap : HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => a (t,x)))
    (l : List Space) (hl : l.length ≤ m) :
    MemLp (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) a) ⊤ (slabMassMeasure T ρ) := by
  let O := slabInterior T
  let f := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) a
  have hAC : slabMassMeasure T ρ ≪ slabVolume T := withDensity_absolutelyContinuous _ _
  have hm : AEStronglyMeasurable f (slabVolume T) :=
    ((ha l).continuousOn.aemeasurable O.isOpen.measurableSet).aestronglyMeasurable
  obtain ⟨G,hG,hRep⟩ := hCap l hl
  obtain ⟨M,hM⟩ := (isCompact_range hG.norm).bddAbove
  apply memLp_top_of_bound (hm.mono_ac hAC) M (hAC.ae_le ?_)
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
  let t : Icc (0:ℝ) T := ⟨y.1,Ioo_subset_Icc_self hy.1⟩
  have he : f y = G t y.2 :=
    (congrFun (orderedSpatialWord_slice_of_C1 isOpen_Ioo ha l y.1 hy.1) y.2).trans (hRep t y.2).symm
  exact (congrArg norm he).trans_le (((G t).norm_coe_le_norm y.2).trans (hM (mem_range_self t)))

private theorem scalarWord_smul_memLp {μ : Measure SpaceTime}
    {a : SpaceTime → ℝ} {w : SpaceTime → Space} (ha : MemLp a ⊤ μ) (hw : MemLp w 2 μ) :
    MemLp (fun y => a y • w y) 2 μ := by
  letI : ENNReal.HolderTriple ⊤ (2 : ℝ≥0∞) 2 := ⟨by simp⟩
  change MemLp (a • w) 2 μ
  exact hw.smul (r := 2) ha

set_option maxHeartbeats 2200000 in
theorem correctedTransportPart_memLp_of_spatialWords {T : ℝ} {ρ : SpaceTime → ℝ} {m : ℕ} {v : SpaceTime → Space}
    (hv : ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v)
      (slabInterior T))
    (hCap : HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => v (t,x)))
    (hvS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (z : List Space → SpaceTime → Space)
    (hz : ∀ l : List Space, l.length ≤ m → MemLp (z l) 2 (slabMassMeasure T ρ))
    (k : Fin 3) (l : List Space) (hl : l.length ≤ m) :
    MemLp (correctedTransportPart v z k l) 2 (slabMassMeasure T ρ) := by
  let μ := slabMassMeasure T ρ
  let a (y : SpaceTime) := v y k
  let f (p : List Space × List Space) (y : SpaceTime) :=
    orderedDerivative (p.1.map fun e => ((0,e) : SpaceTime)) a y • z (axis k::p.2) y
  have hCap' := hCap.map (EuclideanSpace.proj k : Space →L[ℝ] ℝ) hvS
  have ha (l : List Space) : ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) a) (slabInterior T) := by
    let L : Space →L[ℝ] ℝ := EuclideanSpace.proj k
    exact (L.contDiff.comp_contDiffOn (hv l)).congr (orderedSpatialWord_map_of_C1 isOpen_Ioo L hv l)
  have ht (p : List Space × List Space) (hp : p ∈ commutatorPartitions l) : MemLp (f p) 2 μ := by
    have hLen := derivativePartitions_length (ds := l) (p := p) (List.mem_filter.mp hp).1
    have hShort := commutatorPartitions_right_length (l := l) (p := p) hp
    have h₁ := coefficientWord_memLp_top (m := m) (ρ := ρ) (a := a) ha hCap' p.1 (by omega)
    have h₂ := hz (axis k::p.2) (by simp only [List.length_cons]; omega)
    exact scalarWord_smul_memLp (a := orderedDerivative (p.1.map fun e => ((0,e) : SpaceTime)) a)
      (w := z (axis k::p.2)) h₁ h₂
  have hsum (ps : List (List Space × List Space)) (hps : ∀ p ∈ ps, MemLp (f p) 2 μ) :
      MemLp (ps.map f).sum 2 μ := by
    induction ps with
    | nil => simpa only [List.map_nil,List.sum_nil] using (MemLp.zero (μ := μ) (p := 2) (ε := Space))
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hps p List.mem_cons_self).add (ih (fun j hj => hps j (List.mem_cons_of_mem _ hj)))
  exact hsum (commutatorPartitions l) ht

set_option maxHeartbeats 1800000 in
theorem correctedTransportWord_memLp_of_spatialWords {T : ℝ} {ρ : SpaceTime → ℝ} {m : ℕ} {v : SpaceTime → Space}
    (hv : ∀ l : List Space, ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord l) v)
      (slabInterior T))
    (hCap : HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => v (t,x)))
    (hvSlice : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (z F : List Space → SpaceTime → Space)
    (hz : ∀ l : List Space, l.length ≤ m → MemLp (z l) 2 (slabMassMeasure T ρ))
    (hF : ∀ l : List Space, l.length ≤ m → MemLp (F l) 2 (slabMassMeasure T ρ))
    (l : List Space) (hl : l.length ≤ m) :
    MemLp (correctedTransportWord v z F l) 2 (slabMassMeasure T ρ) := by
  rw [correctedTransportWord_eq]
  exact (hF l hl).sub (memLp_finsetSum' _ (fun k _ => correctedTransportPart_memLp_of_spatialWords hv hCap hvSlice z hz k l hl))

end ChaplyginBlowup.Acoustic
