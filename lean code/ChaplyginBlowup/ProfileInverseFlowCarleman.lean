import ChaplyginBlowup.ProfileCylinderMeasure
import ChaplyginBlowup.ProfileInverseFlowJets
import ChaplyginBlowup.DerivativeWeightLpComposition

/-! The manuscript's partition estimate after the actual inverse-flow
change of variables, with angle fixed and the radial weight transported. -/

noncomputable section

open Set MeasureTheory Function Filter
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E]

private theorem memLp_and_lpNorm_cylinder_comp_le {a R C : ℝ} {F : Space × ℝ → Space × ℝ}
    (hF : Measurable F) (hC : 0 ≤ C)
    (hMap : (profileCylinderMeasure a R).map F ≤ ENNReal.ofReal C • profileCylinderMeasure a R)
    {u : Space × ℝ → E} {p : ℝ≥0∞} (hu : MemLp u p (profileCylinderMeasure a R)) :
    MemLp (u ∘ F) p (profileCylinderMeasure a R) ∧
      lpNorm (u ∘ F) p (profileCylinderMeasure a R) ≤ C^(1/p).toReal*lpNorm u p (profileCylinderMeasure a R) := by
  let μ := profileCylinderMeasure a R
  let c := ENNReal.ofReal C
  have hM : MemLp u p (μ.map F) := (hu.smul_measure ENNReal.ofReal_ne_top).mono_measure hMap
  have hComp := hM.comp_of_map hF.aemeasurable
  refine ⟨hComp,?_⟩
  have h := (eLpNorm_mono_measure u hMap).trans (eLpNorm_smul_measure_le c u p μ)
  have hFin : c^(1/p).toReal*eLpNorm u p μ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) hu.eLpNorm_lt_top
  change lpNorm (u ∘ F) p μ ≤ _
  rw [← toReal_eLpNorm hComp.1,← eLpNorm_map_measure hM.1 hF.aemeasurable,← toReal_eLpNorm hu.1]
  simpa only [smul_eq_mul,ENNReal.toReal_mul,← ENNReal.toReal_rpow,c,ENNReal.toReal_ofReal hC]
    using ENNReal.toReal_mono hFin.ne h

variable [NormedSpace ℝ E]

set_option maxHeartbeats 13500000 in
theorem inverseFlow_comp_profileCylinder_iteratedFDeriv_le_weight {X Y : Space → Space}
    (hY : ContDiff ℝ ∞ Y) (hX : ContDiff ℝ 1 X) (hYX : LeftInverse Y X) (hXY : LeftInverse X Y)
    {a R Δ J : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hDisp : ∀ y, ‖X y-y‖ ≤ Δ) (hDet : ∀ y, |(fderiv ℝ X y).det| ≤ J)
    {A r s D H : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r) (hs : 0 ≤ s) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hYJet : ∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n Y x‖ ≤ D*weight n A r)
    (u : Space × ℝ → E) (hu : ContDiff ℝ ∞ u) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hU : ∀ m, MemLp (iteratedFDeriv ℝ m u) p (profileCylinderMeasure a R) ∧
      lpNorm (iteratedFDeriv ℝ m u) p (profileCylinderMeasure a R) ≤ H*weight m A s) :
    let F := Prod.map Y (id : ℝ → ℝ)
    let U := u ∘ F
    let C := (1+Δ/R)^(2*a)*J
    let S := r*((D+1)*s+2)*Real.exp A
    ContDiff ℝ ∞ U ∧ ∀ m, MemLp (iteratedFDeriv ℝ m U) p (profileCylinderMeasure a R) ∧
      lpNorm (iteratedFDeriv ℝ m U) p (profileCylinderMeasure a R) ≤ (C^(1/p).toReal*H)*weight m A S := by
  intro F U C S
  let μ := profileCylinderMeasure a R
  let C₀ := C^(1/p).toReal*H
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans (hDisp 0)
  have hJ : 0 ≤ J := (abs_nonneg _).trans (hDet 0)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hMap : μ.map F ≤ ENNReal.ofReal C • μ :=
    map_profileCylinderMeasure_le_of_inverse hY.continuous hX hYX hXY ha hR hDisp hDet
  obtain ⟨hF,hFJet⟩ := inverseFlowAngleLift_iteratedFDeriv_le_weight Y hY hA hr hD hYJet
  have hCont : ContDiff ℝ ∞ U := hu.comp hF
  have hRead (m : ℕ) := memLp_and_lpNorm_cylinder_comp_le hF.continuous.measurable hC hMap (hU m).1
  refine ⟨hCont,fun m => ?_⟩
  have hF' (n : ℕ) (hn : 0 < n) (x : Space × ℝ) (_ : x ∈ (univ : Set (Space × ℝ))) :
      ‖iteratedFDerivWithin ℝ n F univ x‖ ≤ (D+1)*weight n A r := by
    simpa only [iteratedFDerivWithin_univ] using hFJet n hn x
  have hReadMem (n : ℕ) : AEStronglyMeasurable
      (fun x => (1:ℝ) • iteratedFDerivWithin ℝ n u univ (F x)) μ := by
    simp only [one_smul,iteratedFDerivWithin_univ]
    exact (((contDiff_infty.mp hu n).continuous_iteratedFDeriv').comp hF.continuous).aestronglyMeasurable
  have hReadNorm (n : ℕ) : eLpNorm (fun x => (1:ℝ) • iteratedFDerivWithin ℝ n u univ (F x)) p μ ≤
      ENNReal.ofReal (C₀*weight n A s) := by
    simp only [one_smul,iteratedFDerivWithin_univ]
    have hNorm := (hRead n).2.trans (mul_le_mul_of_nonneg_left (hU n).2 (by positivity))
    have hNorm' : lpNorm (iteratedFDeriv ℝ n u ∘ F) p μ ≤ C₀*weight n A s :=
      hNorm.trans_eq (mul_assoc _ _ _).symm
    change eLpNorm (iteratedFDeriv ℝ n u ∘ Prod.map Y id) p (profileCylinderMeasure a R) ≤ _
    rw [← ofReal_lpNorm (hRead n).1]
    exact ENNReal.ofReal_le_ofReal hNorm'
  have hBounds := eLpNorm_iteratedFDerivWithin_comp_le_weight uniqueDiffOn_univ uniqueDiffOn_univ
    (mapsTo_univ F univ) hF.contDiffOn hu.contDiffOn μ (Eventually.of_forall fun _ => mem_univ _)
    hp (fun _ => (1:ℝ)) hA hC₀ (show 0 ≤ D+1 by positivity) (zero_le_one.trans hr) hs hF' hReadMem hReadNorm m
  have hBound : eLpNorm (iteratedFDeriv ℝ m U) p μ ≤ ENNReal.ofReal (C₀*weight m A S) := by
    simpa only [one_smul,iteratedFDerivWithin_univ] using hBounds
  have hMem : MemLp (iteratedFDeriv ℝ m U) p μ :=
    ⟨((contDiff_infty.mp hCont m).continuous_iteratedFDeriv').aestronglyMeasurable,hBound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hMem,?_⟩
  rw [← toReal_eLpNorm hMem.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal (by unfold weight; positivity))

end ChaplyginBlowup.Ray
