import ChaplyginBlowup.WeightedPhysicalSobolevFlowInput

/-! The ordered sound correction bounds control the actual velocity
and its first spatial Jacobian with the same weight. -/

noncomputable section

open Finset ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

theorem weightedSoundVelocity_norm_and_fderiv_le {a R M : ℝ} (hM : 0 ≤ M)
    {f : Space → AcousticFibre} {x : Space} (hf : DifferentiableAt ℝ f x)
    (h₀ : conjugatingWeight a R x*‖f x‖ ≤ M)
    (h₁ : ∀ i : Fin 3, conjugatingWeight a R x*‖directional (axis i) f x‖ ≤ M) :
    let w (y : Space) := (f y).snd
    conjugatingWeight a R x*‖w x‖ ≤ M ∧
      conjugatingWeight a R x*‖fderiv ℝ w x‖ ≤ 3*M := by
  intro w
  let χ := conjugatingWeight a R x
  have hχ : 0 < χ := conjugatingWeight_pos a R x
  let F := fderiv ℝ w x
  let L := WithLp.sndL 2 ℝ ℝ Space
  have hF : F = L.comp (fderiv ℝ f x) := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hAxis (i : Fin 3) : ‖F (axis i)‖ ≤ M/χ := by
    rw [hF,comp_apply]
    have h := WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (fderiv ℝ f x (axis i))
    exact h.trans ((le_div_iff₀ hχ).mpr (by simpa only [directional,mul_comm] using h₁ i))
  have hOp : ‖F‖ ≤ 3*(M/χ) := by
    apply opNorm_le_bound _ (mul_nonneg (by norm_num) (div_nonneg hM hχ.le))
    intro p
    have hBasis : ∑ i : Fin 3, p i • axis i = p := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr p
    have hImage : F p = ∑ i : Fin 3, p i • F (axis i) := calc
      _ = F (∑ i : Fin 3, p i • axis i) := congrArg F hBasis.symm
      _ = _ := by simp only [map_sum,map_smul]
    calc
      _ = ‖∑ i : Fin 3, p i • F (axis i)‖ := congrArg norm hImage
      _ ≤ ∑ i : Fin 3, ‖p i • F (axis i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ‖p‖*(M/χ) := by
        apply sum_le_sum
        intro i hi
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le p i) (hAxis i) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [Finset.sum_const]; ring
  refine ⟨(mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (f x))
    hχ.le).trans h₀,?_⟩
  calc
    _ ≤ χ*(3*(M/χ)) := mul_le_mul_of_nonneg_left hOp hχ.le
    _ = _ := by field_simp

end ChaplyginBlowup.Acoustic
