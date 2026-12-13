import ChaplyginBlowup.PiolaDerivativeSize
import ChaplyginBlowup.PiolaBackwardBound

/-! Keep the two types of differentiated coefficient products separate
in the fixed-space inverse, so Sobolev product bounds can be applied
to the fields themselves before measuring the time integral. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

def piolaSlabMultiplierTo {T : ℝ} (n : ℕ)
    {C : List Space → SpaceTime → Space →L[ℝ] Space}
    (hC : ∀ l : List Space, l.length ≤ n → MemLp (C l) ∞ (labelSlabMeasure T))
    (l : List Space) : spaceFirstL2 T →L[ℝ] spaceFirstL2 T :=
  if hl : l.length ≤ n then spaceFirstSlabMultiplier (hC l hl) else 0

set_option maxHeartbeats 7000000 in
theorem piolaSpatialOperatorsTo_commutator_eq {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (u : List Space → spaceFirstL2 T) {l : List Space} (hl : l.length ≤ n) :
    let I := (timeBackwardIntegral (E := Space) hT).compLpL 2 (volume : Measure Space)
    spatialWeakCommutator (piolaSpatialOperatorsTo hT n hG hD) u l =
      spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l+
        I (spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l) := by
  intro I
  let A := piolaSpatialOperatorsTo hT n hG hD
  let P := piolaSlabMultiplierTo n hG
  let Q := piolaSlabMultiplierTo n hD
  have hA (j : List Space) (hj : j.length ≤ n) (z : spaceFirstL2 T) :
      A j z = P j z+I (Q j z) := by
    simp only [A,P,Q,piolaSpatialOperatorsTo,piolaSlabMultiplierTo,dif_pos hj,
      piolaSpatialCoefficientOperator,add_apply,ContinuousLinearMap.comp_apply,I]
  have hSum (w : List (List Space × List Space)) (hw : ∀ p ∈ w, p.1.length ≤ n) :
      (w.map (fun p => A p.1 (u p.2))).sum =
        (w.map (fun p => P p.1 (u p.2))).sum+I (w.map (fun p => Q p.1 (u p.2))).sum := by
    induction w with
    | nil => simp
    | cons p w ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [hA _ (hw p List.mem_cons_self),ih (fun r hr => hw r (List.mem_cons_of_mem _ hr)),map_add]
      abel
  exact hSum (commutatorPartitions l) (fun p hp => by
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    omega)

set_option maxHeartbeats 6000000 in
theorem norm_slabPiolaProjection_backwardIntegral_le {T : ℝ} (hT : 0 < T)
    (u : spaceFirstL2 T) :
    let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
    ‖(slabSpatialPiolaSubspace hT).starProjection (I u)‖ ≤ (T/Real.pi)*‖u‖ := by
  intro I
  let e := slabSpatialSlices T
  let y := e.symm u
  have hY : e y = u := e.apply_symm_apply u
  rw [← hY]
  have hI : I (e y) = e (timeBackwardIntegral hT.le y) :=
    (slabSpatialSlices_timeBackwardIntegral hT.le y).symm
  rw [hI,← slabSpatialPiolaSubspace_starProjection hT,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  let P := (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection
  exact (P.comp (timeBackwardIntegral hT.le)).le_of_opNorm_le
    (meanZeroTimeSubspace_backwardIntegral_norm_le hT PiolaSolenoidal) y

set_option maxHeartbeats 6000000 in
theorem piolaProjectedDerivative_coefficientBound {T κ : ℝ} (hT : 0 < T) (n : ℕ)
    {G D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
    (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
    (u d : List Space → spaceFirstL2 T) {l : List Space} (hl : l.length ≤ n)
    (hBound : κ*‖u l‖ ≤ ‖(slabSpatialPiolaSubspace hT).starProjection
      (d l-spatialWeakCommutator (piolaSpatialOperatorsTo hT.le n hG hD) u l)‖) :
    κ*‖u l‖ ≤ ‖d l‖+‖spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
      (T/Real.pi)*‖spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖ := by
  let I := (timeBackwardIntegral (E := Space) hT.le).compLpL 2 (volume : Measure Space)
  let P := (slabSpatialPiolaSubspace hT).starProjection
  let C := spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l
  let D' := spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l
  have h₀ := hBound
  rw [piolaSpatialOperatorsTo_commutator_eq hT.le n hG hD u hl] at h₀
  change κ*‖u l‖ ≤ ‖P (d l-(C+I D'))‖ at h₀
  rw [map_sub,map_add,← sub_sub] at h₀
  refine h₀.trans ((norm_sub_le _ _).trans (add_le_add ?_
    (norm_slabPiolaProjection_backwardIntegral_le hT D')))
  exact (norm_sub_le _ _).trans (add_le_add
    ((slabSpatialPiolaSubspace hT).norm_starProjection_apply_le _)
    ((slabSpatialPiolaSubspace hT).norm_starProjection_apply_le _))

end ChaplyginBlowup.Acoustic
