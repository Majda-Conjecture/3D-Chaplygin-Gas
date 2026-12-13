import ChaplyginBlowup.ProjectionDecay

/-! Use L² duality and integrate over the annuli separately to sum over all input annuli. Only unweighted L² regularity is required at each time. -/
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Dyadic
open Helmholtz

private theorem shells_full : (⋃ i : ℤ, shell i) =ᵐ[volume] (univ : Set Space) := by
  apply eventuallyEq_univ.mpr
  filter_upwards [volume.ae_ne (0 : Space)] with x hx
  exact mem_iUnion.mpr (exists_shell hx)

private theorem pair_by_shell (F G : Fields volume) :
    ‖⟪F,G⟫‖ₑ ≤ ∑' i : ℤ,
      eLpNorm F 2 (volume.restrict (shell i)) * eLpNorm G 2 (volume.restrict (shell i)) := by
  rw [L2.inner_def]
  apply (enorm_integral_le_lintegral_enorm _).trans
  let f (x : Space) := ‖⟪F x,G x⟫‖ₑ
  calc
    _ = ∫⁻ x in ⋃ i : ℤ, shell i, f x := by rw [setLIntegral_congr shells_full, Measure.restrict_univ]
    _ ≤ ∑' i : ℤ, ∫⁻ x in shell i, f x := lintegral_iUnion_le _ _
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro i
      have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) (r := 1)
        ((Lp.memLp F).1.restrict (s := shell i)) ((Lp.memLp G).1.restrict (s := shell i))
        (inner ℝ) 1 (Eventually.of_forall fun x => by
          simpa only [NNReal.coe_one, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (F x) (G x))
      simpa only [f, eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_one, one_mul] using h

/-- For an arbitrary L² source, the output on one annulus is bounded by the sum
of all genuine input norms multiplied by the radius-ratio coefficients. -/
theorem projection_row (j : ℤ) (F : Fields volume) :
    eLpNorm (projection volume F) 2 (volume.restrict (shell j)) ≤
      ∑' i : ℤ, ENNReal.ofReal (decayConstant * (Real.sqrt (sizeRatio i j))^3) *
        eLpNorm F 2 (volume.restrict (shell i)) := by
  let v := restrictInput j (projection volume F)
  have hv : restrictInput j v = v := restrict_idempotent j _
  have hlocal : eLpNorm v 2 (volume.restrict (shell j)) = ‖v‖ₑ := by
    rw [← restrictInput_enorm,hv]
  have hself : ⟪v,v⟫ = ⟪F,projection volume v⟫ := by
    calc
      _ = ⟪projection volume F,restrictInput j v⟫ := restrict_self_adjoint j _ _
      _ = ⟪projection volume F,v⟫ := by rw [hv]
      _ = _ := Submodule.inner_starProjection_left_eq_right _ _ _
  have hn : ‖v‖ₑ * ‖v‖ₑ = ‖⟪F,projection volume v⟫‖ₑ := by
    rw [← hself, real_inner_self_eq_norm_sq, Real.enorm_eq_ofReal (sq_nonneg _), pow_two,
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  rw [← restrictInput_enorm]
  change ‖v‖ₑ ≤ _
  by_cases hz : ‖v‖ₑ = 0
  · simp [hz]
  apply (ENNReal.mul_le_mul_iff_left hz (by finiteness)).mp
  calc
    _ = _ := hn
    _ ≤ _ := pair_by_shell F (projection volume v)
    _ ≤ ∑' i : ℤ, (ENNReal.ofReal (decayConstant * (Real.sqrt (sizeRatio i j))^3) *
        eLpNorm F 2 (volume.restrict (shell i))) * ‖v‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro i
      have h := projection_decay j i v
      rw [hv,hlocal,show sizeRatio j i = sizeRatio i j by unfold sizeRatio; rw [min_comm,max_comm]] at h
      exact (mul_le_mul_right h _).trans_eq (by ac_rfl)
    _ = _ := ENNReal.tsum_mul_right

end ChaplyginBlowup.Dyadic
