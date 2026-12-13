import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.TransversePhysicalForcingMemLp
import ChaplyginBlowup.NewtonianPoisson

/-! The physical gradient at fixed angle costs one spatial-angle slot.
The closed time derivative commutes with that gradient before any
comparison amplitude is applied. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 13500000 in
theorem profile_spatialGradient_mixedArray_bounds {T : ℝ} (hT : 0 < T)
    (U : ℝ × (Space × ℝ) → ℝ) (hU : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (j m : ℕ) (t : Icc (0:ℝ) T) :
    let g (z : ℝ × (Space × ℝ)) := gradient (fun x => U (z.1,(x,z.2.2))) z.2.1
    let A (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T g j t) z m
    let B (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T U j t) z (m+1)
    (∀ z, ‖A z‖ ≤ ‖B z‖) ∧
    ∀ (μ : Measure (Space × ℝ)) (p : ℝ≥0∞), MemLp B p μ → MemLp A p μ ∧ lpNorm A p μ ≤ lpNorm B p μ := by
  intro g A B
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set (Space × ℝ))
  let L : ((Space × ℝ) →L[ℝ] ℝ) →L[ℝ] Space :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((compL ℝ Space (Space × ℝ) ℝ).flip (inl ℝ Space ℝ))
  let D (z : ℝ × (Space × ℝ)) := fderiv ℝ (fun y => U (z.1,y)) z.2
  let u := profileSlabTimeSlice T U j t
  let v (z : Space × ℝ) := L (fderiv ℝ u z)
  let d := transverseLabelAngleAxis
  have hTimeSpace := profile_timeJet_spatialSliceDerivative hT isOpen_univ hU j
  have hD : ContDiffOn ℝ ∞ D S := hTimeSpace.1
  have hRead : EqOn g (L ∘ D) S := by
    intro z hz
    have hSlice : Differentiable ℝ (fun y => U (z.1,y)) := by
      have h : ContDiffOn ℝ ∞ (fun y => U (z.1,y)) univ :=
        hU.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨hz.1,mem_univ _⟩)
      exact differentiableOn_univ.mp (h.differentiableOn (by simp))
    have hPath : HasFDerivAt (fun x : Space => (x,z.2.2)) (inl ℝ Space ℝ) z.2.1 :=
      hasFDerivAt_prodMk_left z.2.1 z.2.2
    have he := (hSlice z.2).hasFDerivAt.comp z.2.1 hPath
    change gradient (fun x => U (z.1,(x,z.2.2))) z.2.1 = L (D z)
    rw [gradient]
    exact congrArg (toDual ℝ Space).symm he.fderiv
  have hJ : profileSlabTimeSlice T g j t = v := by
    have hEq : profileSlabTimeSlice T g j t = profileSlabTimeSlice T (L ∘ D) j t := by
      funext z
      exact iteratedDerivWithin_congr (fun s hs => hRead (show (s,z) ∈ S from ⟨hs,mem_univ _⟩)) t.property
    rw [hEq,profileSlabTimeSlice_map hT L hD j t]
    funext z
    exact congrArg L (hTimeSpace.2 (show ((t:ℝ),z) ∈ S from ⟨t.property,mem_univ _⟩))
  have hu : ContDiff ℝ ∞ u := profileSlabTimeSlice_contDiff hT hU j t
  have hv : ContDiff ℝ ∞ v := L.contDiff.comp (hu.fderiv_right (m := ∞) (by simp))
  have hA : Continuous A := by
    dsimp only [A]
    rw [hJ]
    simpa only [one_smul] using continuous_orderedWordJet_smul d 1 hv m
  have hPoint (z : Space × ℝ) : ‖A z‖ ≤ ‖B z‖ := by
    let K := orderedWordJet d v z m
    let E (i : Fin 4) := ‖orderedWordJet d (directional (d i) u) z m‖^2
    have hCoordinate (i : Fin 3) : (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) i) ∘ v =
        directional (d (Fin.castSucc i)) u := by
      funext x
      change (L (fderiv ℝ u x)) i = fderiv ℝ u x (d (Fin.castSucc i))
      rw [← Newtonian.inner_axis]
      change ⟪(toDual ℝ Space).symm ((fderiv ℝ u x).comp (inl ℝ Space ℝ)),axis i⟫_ℝ = _
      rw [← toDual_apply_apply]
      refine (congrArg (fun A : Space →L[ℝ] ℝ => A (axis i))
        ((toDual ℝ Space).apply_symm_apply ((fderiv ℝ u x).comp (inl ℝ Space ℝ)))).trans ?_
      simp only [comp_apply,inl_apply,d,transverseLabelAngleAxis,Fin.lastCases_castSucc]
    have hSlot (w : Fin m → Fin 4) (i : Fin 3) :
        (K w) i = orderedWordJet d (directional (d (Fin.castSucc i)) u) z m w := by
      let P : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
      change P (orderedDerivative (List.ofFn (d ∘ w)) v z) =
        orderedDerivative (List.ofFn (d ∘ w)) (directional (d (Fin.castSucc i)) u) z
      rw [← hCoordinate i]
      exact (orderedDerivative_map isOpen_univ _ P hv.contDiffOn (mem_univ z)).symm
    have hSum : ‖K‖^2 = ∑ i : Fin 3, E (Fin.castSucc i) := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.norm_sq_eq_of_L2,E]
      rw [sum_comm]
      simp_rw [hSlot]
    dsimp only [A]
    rw [hJ]
    change ‖K‖ ≤ ‖B z‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hSum,← sum_norm_sq_orderedWordJet_directional d u z m]
    let e : Fin 3 ↪ Fin 4 := ⟨Fin.castSucc,Fin.castSucc_injective 3⟩
    change (∑ i : Fin 3, E (e i)) ≤ ∑ i : Fin 4, E i
    rw [← Finset.sum_map (f := E) (s := univ) (e := e)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  refine ⟨hPoint,fun μ p hB => ⟨hB.norm.mono' hA.aestronglyMeasurable (Filter.Eventually.of_forall hPoint),?_⟩⟩
  simpa only [lpNorm_norm hB.aestronglyMeasurable] using lpNorm_mono_real hB.norm hPoint

end ChaplyginBlowup.Acoustic
