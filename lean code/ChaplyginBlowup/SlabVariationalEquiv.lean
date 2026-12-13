import ChaplyginBlowup.BoundedSlabEvolution
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The actual variational matrix of a particle trajectory is invertible.
The inverse candidate solves the reverse linear equation on the same slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

set_option maxHeartbeats 7300000 in
theorem exists_slabVariationalEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : ℝ} (hT : 0 ≤ T)
    {A F : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Icc 0 T))
    (hF₀ : F 0 = ContinuousLinearMap.id ℝ E)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((A t).comp (F t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∃ J : E ≃L[ℝ] E, (J : E →L[ℝ] E) = F t := by
  let Q := -(ContinuousLinearMap.compL ℝ E E E).flip
  let B (t : ℝ) := Q (A t)
  have hB : ContinuousOn B (Icc 0 T) := Q.continuous.comp_continuousOn hA
  obtain ⟨G,hG₀,hG,_⟩ := exists_boundedSlabEvolution hT B 0 hB continuousOn_const
    (ContinuousLinearMap.id ℝ E)
  have hG' (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt G (-((G t).comp (A t))) t := by
    have h := hG t ht
    change HasDerivAt G (-((G t).comp (A t))+(0:ℝ → E →L[ℝ] E) t) t at h
    simpa only [Pi.zero_apply,add_zero] using h
  let V (t : ℝ) := (G t).comp (F t)
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt V 0 (Icc 0 T) t := by
    have h := (hG' t ht).hasDerivWithinAt.clm_comp (hF t ht)
    simpa only [V,neg_comp,comp_assoc,neg_add_cancel] using h
  intro t ht
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hD (fun _ _ => by simp) ⟨le_rfl,hT⟩ ht
  have hV : V t = ContinuousLinearMap.id ℝ E := by
    have h' : ‖V t-V 0‖ ≤ 0 := by simpa only [zero_mul] using h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h')).trans
      (by simp only [V,hG₀,hF₀,comp_id])
  have hLeft : Function.LeftInverse (G t) (F t) := fun x =>
    congrArg (fun L : E →L[ℝ] E => L x) hV
  have hf : Function.Injective (F t) := hLeft.injective
  have hSurj : Function.Surjective (F t) :=
    (LinearMap.injective_iff_surjective (f := (F t).toLinearMap)).mp hf
  let J := ContinuousLinearEquiv.ofBijective (F t) (LinearMap.ker_eq_bot.mpr hf)
    (LinearMap.range_eq_top.mpr hSurj)
  exact ⟨J,ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end ChaplyginBlowup
