import ChaplyginBlowup.PiolaFiniteFixedOrderBudget
import ChaplyginBlowup.PiolaFixedSobolevBudget
import ChaplyginBlowup.OrderedDerivativeSums

/-! A bounded multiplier at the fixed orders of the Piola argument.
The norm uses the ordered derivatives of the same physical product. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem FinitePiolaSpatialCoefficients.fixedSlabProduct {T B : ℝ} {N m : ℕ}
    (hN : 4 ≤ N) (hm : m+2 ≤ N)
    {A : List Space → SpaceTime → Space →L[ℝ] Space} (hA : FinitePiolaSpatialCoefficients T N A)
    (hB : 0 ≤ B)
    (hCap : ∀ I : List (Fin 3), I.length ≤ m → ∀ᵐ z ∂labelSlabMeasure T, ‖A (I.map axis) z‖ ≤ B)
    (u : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo m u) :
    let v := piolaOrderedProduct A u
    HasSpatialWeakDerivativesTo m v ∧
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, let S := slabSpatialSlices T
      S.symm (v []) t x = A [] (t,x) (S.symm (u []) t x)) ∧
    labelTimeSobolevNorm v m ≤ (2:ℝ)^m*(1+(2:ℝ)^m)*B*labelTimeSobolevNorm u m := by
  intro v
  have hMem (l : List Space) (hl : l.length ≤ m) : MemLp (A l) ∞ (labelSlabMeasure T) :=
    hA.bounded l (by omega)
  let M := piolaSlabMultiplierTo m hMem
  have hM (l : List (Fin 3)) (hl : l.length ≤ m) : ‖M (l.map axis)‖ ≤ B := by
    have hlen : (l.map axis).length ≤ m := by simpa only [List.length_map] using hl
    have hb := hMem (l.map axis) hlen
    rw [show M (l.map axis) = spaceFirstSlabMultiplier hb by exact dif_pos hlen]
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro u
    obtain ⟨w,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
    simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier hb).le_of_opNorm_le (boundedL2Multiplier_norm_le hb hB (hCap l hl)) w
  have hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, let S := slabSpatialSlices T
      S.symm (v []) t x = A [] (t,x) (S.symm (u []) t x) := by
    rw [show v [] = piolaSlabProduct (A []) (u []) from piolaOrderedProduct_nil A u]
    exact hA.product_slices_ae hN u hu [] [] (by simp) (by simp)
  refine ⟨hA.orderedProduct_weakDerivatives_to hN (by omega) u hu,hRep,?_⟩
  let L := labelTimeSobolevNorm u m
  have hL : 0 ≤ L := labelTimeSobolevNorm_nonneg _ _
  have hEq (l : List Space) (hl : l.length ≤ m) : v l = M [] (u l)+spatialWeakCommutator M u l := by
    have h := sum_derivativePartitions_principalTerm l (fun p q => piolaSlabProduct (A p) (u q))
    change v l = piolaSlabProduct (A []) (u l)+
      spatialProductCommutator (fun j => piolaSlabProduct (A j)) u l at h
    have he : ([] : List Space).length ≤ m := Nat.zero_le _
    rw [spatialProductCommutator_eq_bounded hMem u l hl,
      piolaSlabProduct_eq_of_memLp (slabProductMemLp_of_bounded (hMem [] he) (u l)),
      slabProduct_eq_bounded (hMem [] he)] at h
    simpa only [M,piolaSlabMultiplierTo,dif_pos he] using h
  have hWord (k : ℕ) (hk : k ≤ m) (i : Fin k → Fin 3) :
      ‖v ((List.ofFn i).map axis)‖ ≤ (1+(2:ℝ)^m)*B*L := by
    let I := List.ofFn i
    have hI : I.length ≤ m := by simpa only [I,List.length_ofFn] using hk
    have hLead : ‖M [] (u (I.map axis))‖ ≤ B*L :=
      ((M []).le_opNorm _).trans (mul_le_mul (hM [] (Nat.zero_le _))
        ((norm_weakWord_le_maximum u i).trans (spatialWordMaximum_le_labelTimeSobolevNorm u hk))
        (norm_nonneg _) hB)
    have hComm := norm_spatialWeakCommutator_le_of_operatorBound M u I hB hL
      (fun w _ hw => hM w (hw.trans hI))
      (fun j hj => spatialWordMaximum_le_labelTimeSobolevNorm u (hj.le.trans hI))
    have hComm' : ‖spatialWeakCommutator M u (I.map axis)‖ ≤ (2:ℝ)^m*B*L :=
      hComm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) hB) hL)
    rw [hEq _ (by simpa only [List.length_map] using hI)]
    exact (norm_add_le _ _).trans ((add_le_add hLead hComm').trans_eq (by ring))
  calc
    _ ≤ (2:ℝ)^m*((1+(2:ℝ)^m)*B*L) :=
      labelTimeSobolevNorm_le_of_wordMaximum v m (by positivity)
        (fun k hk => Finset.sup'_le _ _ fun i _ => hWord k hk i)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
