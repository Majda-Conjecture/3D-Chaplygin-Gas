import ChaplyginBlowup.JacobiCorrectedSobolevTrace
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.AcousticForceMassNorm
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The actual forcing for a differentiated corrected velocity is square
integrable on the mass slab. Only the finite orders supplied by the
background and the same z enter this regularity argument. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Ordered spatial derivatives on an interior time slice agree with the
spatial directions of the spacetime derivative. -/
theorem spatialWord_on_timeSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) {f : SpaceTime → E} (hf : ContDiffOn ℝ ∞ f O)
    {t : ℝ} (ht : ∀ x, (t,x) ∈ O) (l : List Space) (x : Space) :
    orderedDerivative l (fun y : Space => f (t,y)) x =
      orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) f (t,x) := by
  have heq : orderedDerivative l (fun y : Space => f (t,y)) =
      fun y => orderedDerivative (l.map fun d => ((0,d) : SpaceTime)) f (t,y) := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      simp only [orderedDerivative,List.map_cons,ih]
      funext y
      have hd := ((orderedDerivative_contDiffOn hO (l.map fun e => ((0,e) : SpaceTime)) hf).contDiffAt
        (hO.mem_nhds (ht y))).differentiableAt (by simp)
      exact congrArg (fun A : Space →L[ℝ] E => A d)
        ((hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)).fderiv)
  exact congrFun heq x

/-- The material derivative of a spatial word of the same corrected field. -/
def correctedTransportWord (v : SpaceTime → Space) (z F : List Space → SpaceTime → Space)
    (l : List Space) (y : SpaceTime) : Space :=
  WithLp.toLp 2 fun i => F l y i-∑ k : Fin 3,
    weakSpatialFluxCommutator (fun w => v w k) (fun j w => z (axis k::j) w i) l y

private theorem coefficientWord_memLp_top {T : ℝ} {ρ : SpaceTime → ℝ} {m : ℕ}
    {a : SpaceTime → ℝ} (ha : ContDiffOn ℝ ∞ a (slabInterior T))
    (hCap : HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => a (t,x)))
    (l : List Space) (hl : l.length ≤ m) :
    MemLp (orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) a) ⊤ (slabMassMeasure T ρ) := by
  let O := slabInterior T
  let f := orderedDerivative (l.map fun e => ((0,e) : SpaceTime)) a
  have hAC : slabMassMeasure T ρ ≪ slabVolume T := withDensity_absolutelyContinuous _ _
  have hm : AEStronglyMeasurable f (slabVolume T) :=
    ((orderedDerivative_contDiffOn O.isOpen _ ha).continuousOn.aemeasurable O.isOpen.measurableSet).aestronglyMeasurable
  obtain ⟨G,hG,hRep⟩ := hCap l hl
  obtain ⟨M,hM⟩ := (isCompact_range hG.norm).bddAbove
  apply memLp_top_of_bound (hm.mono_ac hAC) M (hAC.ae_le ?_)
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
  let t : Icc (0:ℝ) T := ⟨y.1,Ioo_subset_Icc_self hy.1⟩
  have he : f y = G t y.2 :=
    (spatialWord_on_timeSlice O.isOpen ha (fun x => ⟨hy.1,mem_univ x⟩) l y.2).symm.trans (hRep t y.2).symm
  exact (congrArg norm he).trans_le (((G t).norm_coe_le_norm y.2).trans (hM (mem_range_self t)))

/-- The kth component of the transport vector field contributes this
vector to the commutator. Its differentiated z has order at most |l|. -/
def correctedTransportPart (v : SpaceTime → Space) (z : List Space → SpaceTime → Space)
    (k : Fin 3) (l : List Space) : SpaceTime → Space :=
  ((commutatorPartitions l).map fun p y =>
    orderedDerivative (p.1.map fun e => ((0,e) : SpaceTime)) (fun w => v w k) y •
      z (axis k::p.2) y).sum

theorem correctedTransportPart_component (v : SpaceTime → Space) (z : List Space → SpaceTime → Space)
    (k i : Fin 3) (l : List Space) (y : SpaceTime) :
    correctedTransportPart v z k l y i =
      weakSpatialFluxCommutator (fun w => v w k) (fun j w => z (axis k::j) w i) l y := by
  unfold correctedTransportPart weakSpatialFluxCommutator
  induction commutatorPartitions l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,ih]
    rw [mul_comm]

theorem correctedTransportWord_eq (v : SpaceTime → Space) (z F : List Space → SpaceTime → Space)
    (l : List Space) : correctedTransportWord v z F l = F l-∑ k : Fin 3, correctedTransportPart v z k l := by
  funext y
  ext i
  let p : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  change _ = p ((F l-∑ k : Fin 3, correctedTransportPart v z k l) y)
  rw [Pi.sub_apply,Finset.sum_apply,map_sub,map_sum]
  change F l y i-_ = F l y i-_
  congr 1
  exact Finset.sum_congr rfl fun k _ => (correctedTransportPart_component v z k i l y).symm

private theorem scalarWord_smul_memLp {μ : Measure SpaceTime}
    {a : SpaceTime → ℝ} {w : SpaceTime → Space} (ha : MemLp a ⊤ μ) (hw : MemLp w 2 μ) :
    MemLp (fun y => a y • w y) 2 μ := by
  letI : ENNReal.HolderTriple ⊤ (2 : ℝ≥0∞) 2 := ⟨by simp⟩
  change MemLp (a • w) 2 μ
  exact hw.smul (r := 2) ha

set_option maxHeartbeats 2200000 in
theorem correctedTransportPart_memLp {T : ℝ} {ρ : SpaceTime → ℝ} {m : ℕ} {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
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
  have ha := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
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
theorem correctedTransportWord_memLp {T : ℝ} {ρ : SpaceTime → ℝ} {m : ℕ} {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ ∞ v (slabInterior T))
    (hCap : HasContinuousBoundedSpatialDerivativesTo m (fun (t : Icc (0:ℝ) T) x => v (t,x)))
    (hvSlice : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (z F : List Space → SpaceTime → Space)
    (hz : ∀ l : List Space, l.length ≤ m → MemLp (z l) 2 (slabMassMeasure T ρ))
    (hF : ∀ l : List Space, l.length ≤ m → MemLp (F l) 2 (slabMassMeasure T ρ))
    (l : List Space) (hl : l.length ≤ m) :
    MemLp (correctedTransportWord v z F l) 2 (slabMassMeasure T ρ) := by
  rw [correctedTransportWord_eq]
  exact (hF l hl).sub (memLp_finsetSum' _ (fun k _ => correctedTransportPart_memLp hv hCap hvSlice z hz k l hl))

end ChaplyginBlowup.Acoustic
