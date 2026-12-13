import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The differentiated velocity coefficient costs exactly one spatial
derivative of the original velocity, measured in the physical L² norm. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem norm_orderedDerivative_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Space → E}
    (hv : ContDiff ℝ ∞ V) (I : List (Fin 3)) (x : Space) :
    ‖orderedDerivative (I.map axis) (fderiv ℝ V) x‖ ≤
      ‖iteratedFDeriv ℝ (I.length+1) V x‖ := by
  let l := I.map axis
  let n := I.length
  let A := fderiv ℝ V
  have hA : ContDiff ℝ ∞ A := hv.fderiv_right (by simp)
  change ‖orderedDerivative l A x‖ ≤ ‖iteratedFDeriv ℝ (n+1) V x‖
  refine (orderedDerivative l A x).opNorm_le_bound (norm_nonneg _) ?_
  intro e
  let w (i : Fin n) := axis (I.get i)
  have hw : List.ofFn w = l := by
    change List.ofFn (axis ∘ I.get) = I.map axis
    rw [← List.map_ofFn,List.ofFn_get]
  have he : orderedDerivative l A x e = orderedDerivative (e::l) V x := by
    let L : (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
    have h1 := orderedDerivative_map isOpen_univ l L hA.contDiffOn (mem_univ x)
    change orderedDerivative l (directional e V) x = orderedDerivative l A x e at h1
    exact h1.symm.trans (orderedDerivative_directional isOpen_univ l e hv.contDiffOn (mem_univ x))
  have hc : List.ofFn (Fin.cons e w) = e::l := by
    rw [List.ofFn_succ,Fin.cons_zero]
    simp only [Fin.cons_succ,hw]
  rw [he,← hc,← iteratedFDeriv_apply_directionWord (n+1) (Fin.cons e w) hv x]
  have h := (iteratedFDeriv ℝ (n+1) V x).le_opNorm (Fin.cons e w)
  simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    show ∀ i : Fin n, ‖w i‖ = 1 by intro i; simp [w,axis,PiLp.norm_single],Finset.prod_const_one,mul_one]
    using h

theorem lpNorm_fderiv_coordinate_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Space → E}
    (hv : ContDiff ℝ ∞ V) (I : List (Fin 3))
    (hMem : MemLp (iteratedFDeriv ℝ (I.length+1) V) 2 (volume : Measure Space)) :
    let A := orderedDerivative (I.map axis) (fderiv ℝ V)
    MemLp A 2 (volume : Measure Space) ∧
      lpNorm A 2 volume ≤ lpNorm (iteratedFDeriv ℝ (I.length+1) V) 2 volume := by
  intro A
  have hJ : ContDiff ℝ ∞ (fderiv ℝ V) := hv.fderiv_right (by simp)
  have hA : Continuous A := continuousOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ _ hJ.contDiffOn).continuousOn
  have hBd := norm_orderedDerivative_fderiv_le hv I
  refine ⟨hMem.norm.mono hA.aestronglyMeasurable (Eventually.of_forall fun x =>
    (hBd x).trans (le_abs_self _)),?_⟩
  exact (lpNorm_mono_real hMem.norm hBd).trans_eq (lpNorm_norm hMem.1 2)

theorem lpNorm_velocityJacobian_coordinate_le {v : SpaceTime → Space} {t : ℝ}
    (hv : ContDiff ℝ ∞ (fun x : Space => v (t,x))) (I : List (Fin 3))
    (hMem : MemLp (iteratedFDeriv ℝ (I.length+1) (fun x : Space => v (t,x))) 2 (volume : Measure Space)) :
    let A := orderedDerivative (I.map axis) (fun x => velocityJacobian v (t,x))
    MemLp A 2 (volume : Measure Space) ∧
      lpNorm A 2 volume ≤ lpNorm (iteratedFDeriv ℝ (I.length+1) (fun x : Space => v (t,x))) 2 volume :=
  lpNorm_fderiv_coordinate_le hv I hMem

set_option maxHeartbeats 8700000 in
theorem lpNorm_velocitySkew_coordinate_le {v : SpaceTime → Space} {t : ℝ}
    (hv : ContDiff ℝ ∞ (fun x : Space => v (t,x))) (I : List (Fin 3))
    (hMem : MemLp (iteratedFDeriv ℝ (I.length+1) (fun x : Space => v (t,x))) 2 (volume : Measure Space)) :
    let A := orderedDerivative (I.map axis) (fun x => velocitySkew v (t,x))
    MemLp A 2 (volume : Measure Space) ∧
      lpNorm A 2 volume ≤ 2*lpNorm (iteratedFDeriv ℝ (I.length+1) (fun x : Space => v (t,x))) 2 volume := by
  intro A
  let V (x : Space) := v (t,x)
  let D := fderiv ℝ V
  let l := I.map axis
  let Adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint
  let L := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)-Adj.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiff ℝ ∞ D := hv.fderiv_right (by simp)
  have hA : ContDiff ℝ ∞ (fun x => velocitySkew v (t,x)) := L.contDiff.comp hD
  have hDom (x : Space) : ‖A x‖ ≤ 2*‖iteratedFDeriv ℝ (I.length+1) V x‖ := by
    have he : A x = L (orderedDerivative l D x) :=
      orderedDerivative_map isOpen_univ l L hD.contDiffOn (mem_univ x)
    rw [he]
    let y := orderedDerivative l D x
    change ‖y-Adj y‖ ≤ _
    calc
      _ ≤ ‖y‖+‖Adj y‖ := norm_sub_le _ _
      _ = 2*‖y‖ := by rw [Adj.norm_map,two_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_orderedDerivative_fderiv_le hv I x) (by norm_num)
  have hSmooth : Continuous A :=
    continuousOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hA.contDiffOn).continuousOn
  have hA₂ := hMem.of_le_mul hSmooth.aestronglyMeasurable (Eventually.of_forall hDom)
  have h := lpNorm_mono_real (hMem.norm.const_mul 2) hDom
  change lpNorm A 2 volume ≤ lpNorm ((2:ℝ) • fun x => ‖iteratedFDeriv ℝ (I.length+1) V x‖) 2 volume at h
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),lpNorm_norm hMem.1] at h
  exact ⟨hA₂,h⟩

end ChaplyginBlowup.Acoustic
