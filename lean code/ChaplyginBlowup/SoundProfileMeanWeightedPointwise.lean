import ChaplyginBlowup.SoundProfileMeanPhysicalFromCylinder
import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.WeightedSpatialWordPointwise

/-! The completed prefix controls its actual mean sound components in
the original pointwise spatial weight. The zero terminal mean is kept. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight Ray

set_option maxHeartbeats 16500000 in
theorem ClosedSoundProfilePrefix.mean_soundWeightedPointwise :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
      {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
      (hT : 0 < T) (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R),
      let χ := conjugatingWeight a R
      ∀ i ∈ Finset.Icc 2 N, ∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)) (x : Space),
        χ x*‖orderedDerivative (w.map axis) (fun y => (P.mean i (t,y)).snd) x‖ ≤
          C₀*P.meanCap i 0*weight (w.length+2) (max P.A 33) P.r := by
  obtain ⟨C,hC,emb⟩ := exists_weightedSpatialWord_pointwise_le_of_orderedWordL2 (E := AcousticFibre)
  let L := (snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap
  let B := (Real.sqrt (2*Real.pi))⁻¹
  have hB : 0 < B := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨C*B*(1+‖L‖),by positivity,?_⟩
  intro T a R N X normal K old φ amp lead P hT ha hR χ i hi t w x
  have hCap₀ := (P.caps_nonneg i 0).1
  have hR₀ := zero_le_one.trans P.radius_one_le
  have hW : 0 ≤ weight (w.length+2) (max P.A 33) P.r := by unfold weight; positivity
  by_cases hTop : i=N
  · subst i
    have hz : (fun y : Space => (P.mean N (t,y)).snd) = (fun _ => (0:ℝ)) := by
      rw [P.mean_incoming_zero]
      rfl
    rw [hz]
    have hZero : orderedDerivative (w.map axis) (fun _ : Space => (0:ℝ)) = 0 := by
      generalize w.map axis = ds
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        rw [orderedDerivative,ih]
        funext y
        change fderiv ℝ (fun _ : Space => (0:ℝ)) y d = 0
        simp
    rw [hZero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
  · have hle := (Finset.mem_Icc.mp hi).2
    have hi' : i ∈ Finset.Icc 1 (N-1) := Finset.mem_Icc.mpr ⟨
      (by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1,by omega⟩
    have hSmooth := P.mean_smooth i hi'
    let g (y : Space) := soundFibreEquiv (P.mean i (t,y))
    have hg : ContDiff ℝ ∞ g := soundFibreEquiv.contDiff.comp (contDiffOn_univ.mp
      (hSmooth.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ _ => ⟨t.property,mem_univ _⟩)))
    have hWord (j : ℕ) (_hj : j ≤ w.length+2) :
        let U (y : Space) := orderedWordJet axis g y j
        MemLp U 2 (densityMeasure (fun y => (χ y)^2)) ∧
          lpNorm U 2 (densityMeasure (fun y => (χ y)^2)) ≤ (B*P.meanCap i 0)*weight j P.A P.r := by
      have hBase := (P.mean_bounds i hi' t 0 (Nat.zero_le _) j)
      obtain ⟨hMem,hNorm⟩ := profileMean_physicalTimeArray_of_cylinder (a := a) (R := R)
        hT (P.mean i) hSmooth 0 j t (by simpa only [inv_one] using hBase.1)
      have hBound : lpNorm (fun y => orderedWordJet axis g y j) 2 (densityMeasure (fun y => (χ y)^2)) ≤
          (B*P.meanCap i 0)*weight j P.A P.r := by
        rw [show g = (fun y => soundFibreEquiv (profileSlabTimeSlice T (P.mean i) 0 t y)) by
          funext y; simp only [g,profileSlabTimeSlice,iteratedDerivWithin_zero]]
        rw [hNorm]
        exact (mul_le_mul_of_nonneg_left (by simpa only [inv_one,Nat.add_zero] using hBase.2.1) hB.le).trans_eq (by ring)
      refine ⟨?_,hBound⟩
      simpa only [g,profileSlabTimeSlice,iteratedDerivWithin_zero] using hMem
    have hBound := emb ha hR P.exponent_nonneg P.radius_one_le (mul_nonneg hB.le hCap₀) hg w hWord x
    have hEq : (fun y : Space => (P.mean i (t,y)).snd) = L ∘ g := by
      funext y
      simp only [Function.comp_apply,L,g,coe_comp,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [hEq,orderedDerivative_map isOpen_univ _ L hg.contDiffOn (mem_univ x)]
    have hχ := (conjugatingWeight_pos a R x).le
    calc
      _ ≤ ‖L‖*(χ x*‖orderedDerivative (w.map axis) g x‖) :=
        (mul_le_mul_of_nonneg_left (L.le_opNorm _) hχ).trans_eq (by ring)
      _ ≤ ‖L‖*(C*(B*P.meanCap i 0)*weight (w.length+2) (max P.A 33) P.r) :=
        mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
      _ = ‖L‖*(C*B*P.meanCap i 0*weight (w.length+2) (max P.A 33) P.r) := by ring
      _ ≤ (1+‖L‖)*(C*B*P.meanCap i 0*weight (w.length+2) (max P.A 33) P.r) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = _ := by ring

end ChaplyginBlowup.Acoustic
