import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.SmoothBilinearSobolev
import Mathlib.Data.Nat.Choose.Bounds

/-! The spatial Leibniz estimate at a smaller Gevrey radius. The first
factor may have a constant far-field value, since only its sup norm is used. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic

private theorem gevrey_spatial_factor_mul_le {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (a b : ℕ) :
    (A*R^a*(a.factorial:ℝ)^2)*(B*R^b*(b.factorial:ℝ)^2) ≤
      A*B*R^(a+b)*((a+b).factorial:ℝ)^2 := by
  have hNat := Nat.le_of_dvd (Nat.factorial_pos (a+b)) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  have hFact : (a.factorial:ℝ)*(b.factorial:ℝ) ≤ ((a+b).factorial:ℝ) := by exact_mod_cast hNat
  calc
    _ = A*B*R^(a+b)*((a.factorial:ℝ)*(b.factorial:ℝ))^2 := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hFact 2) (by positivity)

set_option maxHeartbeats 11700000 in
theorem orderedDerivative_gevreyBilinear_bound {K E F : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : K →L[ℝ] E →L[ℝ] F) {g : Space → K} (hg : ContDiff ℝ ∞ g)
    {f : Space → E} (hf : ContDiff ℝ ∞ f) {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hG : ∀ (l : List (Fin 3)) x, ‖orderedDerivative (l.map axis) g x‖ ≤
      A*R^l.length*(l.length.factorial:ℝ)^2)
    (hF : ∀ l : List (Fin 3), let W := orderedDerivative (l.map axis) f
      MemLp W 2 (volume : Measure Space) ∧ lpNorm W 2 volume ≤ B*R^l.length*(l.length.factorial:ℝ)^2)
    (I : List (Fin 3)) :
    let D := orderedDerivative (I.map axis) (fun x => P (g x) (f x))
    MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤
      (‖P‖*A*B)*(2*R)^I.length*(I.length.factorial:ℝ)^2 := by
  intro D
  let U (q : List (Fin 3) × List (Fin 3)) (x : Space) :=
    P (orderedDerivative (q.1.map axis) g x) (orderedDerivative (q.2.map axis) f x)
  let C := ‖P‖*(A*B*R^I.length*(I.length.factorial:ℝ)^2)
  have he : D = ((derivativePartitions I).map U).sum := by
    funext x
    have h := orderedDerivative_clm_apply isOpen_univ (I.map axis)
      (P.contDiff.comp hg).contDiffOn hf.contDiffOn (mem_univ x)
    change D x = _ at h
    simp only [h,derivativePartitions_map,List.map_map]
    let ev : (Space → F) →ₗ[ℝ] F := LinearMap.proj x
    change _ = ev (((derivativePartitions I).map U).sum)
    rw [map_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    change orderedDerivative (q.1.map axis) (P ∘ g) x (orderedDerivative (q.2.map axis) f x) = U q x
    rw [orderedDerivative_map isOpen_univ _ P hg.contDiffOn (mem_univ x)]
    rfl
  have hTerm (q : List (Fin 3) × List (Fin 3)) (hq : q ∈ derivativePartitions I) :
      MemLp (U q) 2 (volume : Measure Space) ∧ lpNorm (U q) 2 volume ≤ C := by
    let W := orderedDerivative (q.2.map axis) f
    let S := ‖P‖*(A*R^q.1.length*(q.1.length.factorial:ℝ)^2)
    have hS : 0 ≤ S := by dsimp only [S]; positivity
    have hW := hF q.2
    have hPoint (x : Space) : ‖U q x‖ ≤ S*‖W x‖ := calc
      _ ≤ ‖P (orderedDerivative (q.1.map axis) g x)‖*‖W x‖ := (P _).le_opNorm _
      _ ≤ (‖P‖*‖orderedDerivative (q.1.map axis) g x‖)*‖W x‖ :=
        mul_le_mul_of_nonneg_right (P.le_opNorm _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hG q.1 x) (norm_nonneg P)) (norm_nonneg _)
    have hContinuous : Continuous (U q) := continuousOn_univ.mp
      (((P.contDiff.comp_contDiffOn (orderedDerivative_contDiffOn isOpen_univ _ hg.contDiffOn)).clm_apply
        (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).continuousOn)
    have hMem := hW.1.of_le_mul hContinuous.aestronglyMeasurable (Eventually.of_forall hPoint)
    have hNorm := lpNorm_mono_real (hW.1.norm.const_mul S) hPoint
    change lpNorm (U q) 2 volume ≤ lpNorm (S • fun x => ‖W x‖) 2 volume at hNorm
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hS,lpNorm_norm hW.1.1] at hNorm
    have hLen := derivativePartitions_length hq
    refine ⟨hMem,hNorm.trans ((mul_le_mul_of_nonneg_left hW.2 hS).trans ?_)⟩
    calc
      _ = ‖P‖*((A*R^q.1.length*(q.1.length.factorial:ℝ)^2)*
          (B*R^q.2.length*(q.2.length.factorial:ℝ)^2)) := by dsimp only [S]; ring
      _ ≤ _ := by
        dsimp only [C]
        rw [← hLen]
        exact mul_le_mul_of_nonneg_left (gevrey_spatial_factor_mul_le hA hB hR _ _) (norm_nonneg P)
  rw [he]
  obtain ⟨hMem,hNorm⟩ := lpNorm_list_sum_le_of_uniform (derivativePartitions I) U C hTerm
  simp only [derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat] at hNorm
  exact ⟨hMem,hNorm.trans_eq (by dsimp only [C]; rw [mul_pow]; ring)⟩

end ChaplyginBlowup.Seed
