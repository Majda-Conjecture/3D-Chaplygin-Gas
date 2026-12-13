import ChaplyginBlowup.SoundSlabLinearTimeLeibniz
import ChaplyginBlowup.SoundPhysicalSmooth

/-! The derivative of the same physical state satisfies the homogeneous
linearized equation, including the two closed-slab endpoints. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 7300000 in
theorem soundSlab_state_equation_from_jets {T : ℝ} (hT : 0 < T) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∀ (Z : List (Fin 3) → C(I,Space →ᵇ AcousticFibre)),
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
      (∀ l, ∃ D : I → (Space →ᵇ AcousticFibre),
        (∀ t x, D t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
        ∀ t : I, HasDerivWithinAt (fun s => Z l (projIcc 0 T hT.le s)) (D t) I t) →
      let W (z : SpaceTime) := soundRest+Z [] (projIcc 0 T hT.le z.1) z.2
      ContDiffOn ℝ ∞ W S ∧
        EqOn (fun z => fderivWithin ℝ W S z (1,0)) (fun z => ∑ i : Fin 3,
          soundPrincipal (axis i) (W z) (fderivWithin ℝ W S z (0,axis i))) S := by
  intro I S Z hX hD W
  refine ⟨contDiffOn_const.add (soundPhysical_jet_smoothOn hT.le Z hX hD []),?_⟩
  obtain ⟨D,hD,hTime⟩ := hD []
  rintro ⟨t,x⟩ hz
  let s : I := ⟨t,hz.1⟩
  have ht : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le hz.1
  let R (i : Fin 3) := Z [i] s x
  let B := soundSpatialDifferential R
  have hSpace : HasFDerivAt (Z [] (projIcc 0 T hT.le t) : Space → AcousticFibre) B x := by
    rw [ht]
    exact hX [] s x
  have hDiff := (hasFDerivWithinAt_eval_time_space (hTime s) hSpace).const_add soundRest
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hW : fderivWithin ℝ W S (t,x) = (fst ℝ ℝ Space).smulRight (D s x)+B.comp (snd ℝ ℝ Space) :=
    hDiff.fderivWithin (hs (t,x) hz)
  have hTimeValue : fderivWithin ℝ W S (t,x) (1,0) = D s x := by
    simp only [hW,add_apply,smulRight_apply,comp_apply,coe_fst',coe_snd',one_smul,map_zero,add_zero]
  have hAxis (i : Fin 3) : fderivWithin ℝ W S (t,x) (0,axis i) = R i := by
    simp only [hW,add_apply,smulRight_apply,comp_apply,coe_fst',coe_snd',zero_smul,zero_add,
      B,soundSpatialDifferential_axis]
  change fderivWithin ℝ W S (t,x) (1,0) = _
  rw [hTimeValue,hD,soundPhysicalRHS_nil]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hAxis,W,ht,R]

set_option maxHeartbeats 7400000 in
theorem soundSlab_time_derivative_linearized {T : ℝ} (hT : 0 < T)
    {Z : SpaceTime → AcousticFibre} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let U (z : SpaceTime) := fderivWithin ℝ Z S z (1,0)
    ContDiffOn ℝ ∞ Z S →
    EqOn U (fun z => ∑ i : Fin 3, soundPrincipal (axis i) (Z z)
      (fderivWithin ℝ Z S z (0,axis i))) S →
    ContDiffOn ℝ ∞ U S ∧
      EqOn (fun z => fderivWithin ℝ U S z (1,0)) (fun z => ∑ i : Fin 3,
        (soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z (0,axis i)) +
         soundPrincipal (axis i) (U z) (fderivWithin ℝ Z S z (0,axis i)))) S := by
  intro S U hZ hEq
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨orderedDerivativeWithin_contDiffOn hs hZ [(1,0)],?_⟩
  intro z hz
  let B (i : Fin 3) (y : SpaceTime) := soundPrincipal (axis i) (Z y) (fderivWithin ℝ Z S y (0,axis i))
  have hB (i : Fin 3) : ContDiffOn ℝ ∞ (B i) S :=
    ((soundPrincipal (axis i)).contDiff.comp_contDiffOn hZ).clm_apply
      (orderedDerivativeWithin_contDiffOn hs hZ [(0,axis i)])
  have hD (i : Fin 3) := (hB i).differentiableOn (by simp) z hz
  calc
    fderivWithin ℝ U S z (1,0) = ∑ i : Fin 3, fderivWithin ℝ (B i) S z (1,0) := by
      rw [fderivWithin_congr' hEq hz, fderivWithin_fun_sum (hs z hz) (fun i _ => hD i),
        _root_.sum_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hRange (f : ℕ → AcousticFibre) : (∑ j ∈ range 2, f j) = f 0 + f 1 := by
        rw [sum_range_succ,sum_range_one]
      have h := soundSlab_principal_timeLeibniz hT 1 i hZ hZ hz
      simpa only [hRange,Nat.choose_zero_right,Nat.choose_self,one_nsmul,Nat.sub_zero,Nat.sub_self,
        List.replicate_succ,List.replicate_zero,orderedDerivativeWithin,B,U] using h

end ChaplyginBlowup.Acoustic
