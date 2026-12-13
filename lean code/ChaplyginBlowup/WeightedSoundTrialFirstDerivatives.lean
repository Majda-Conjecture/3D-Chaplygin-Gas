import ChaplyginBlowup.WeightedSoundVelocityFirstDerivative

/-! Fixed Cartesian words and the first strong time layer bound the
joint derivative of the physical sound and velocity correction. -/

noncomputable section

open Finset ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

theorem weightedSoundTrial_firstOrderCaps {F : SpaceTime → AcousticFibre}
    {z : SpaceTime} {a R M : ℝ} (hM : 0 ≤ M) (hF : DifferentiableAt ℝ F z) :
    let χ := conjugatingWeight a R z.2
    χ*‖F z‖ ≤ M →
    χ*‖fderiv ℝ F z (1,0)‖ ≤ M →
    (∀ i : Fin 3, χ*‖fderiv ℝ F z (0,axis i)‖ ≤ M) →
    let s (y : SpaceTime) := (F y).fst
    let w (y : SpaceTime) := (F y).snd
    χ*|s z| ≤ M ∧ χ*‖w z‖ ≤ M ∧
      χ*‖fderiv ℝ s z‖ ≤ 4*M ∧ χ*‖fderiv ℝ w z‖ ≤ 4*M := by
  intro χ hVal hTime hSpace s w
  have hχ : 0 < χ := conjugatingWeight_pos a R z.2
  let H := fderiv ℝ F z
  let L := WithLp.fstL 2 ℝ ℝ Space
  let S := WithLp.sndL 2 ℝ ℝ Space
  have hHB : ‖H‖ ≤ 4*(M/χ) := by
    apply opNorm_le_bound _ (by positivity)
    intro p
    have hBasis : ∑ i : Fin 3, p.2 i • axis i = p.2 := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr p.2
    have hImage : H p = p.1 • H (1,0)+∑ i : Fin 3, p.2 i • H (0,axis i) := by
      have hSplit : p = p.1 • ((1,0) : SpaceTime)+(0,p.2) := by ext <;> simp
      have hVec : (0,p.2) = (inr ℝ ℝ Space) (∑ i : Fin 3, p.2 i • axis i) := by rw [hBasis]; rfl
      calc
        H p = H (p.1 • ((1,0) : SpaceTime)+(inr ℝ ℝ Space) (∑ i : Fin 3, p.2 i • axis i)) :=
          congrArg H (hSplit.trans (congrArg (p.1 • ((1,0) : SpaceTime)+·) hVec))
        _ = _ := by simp only [map_add,map_sum,map_smul,inr_apply]
    have hTb : ‖H (1,0)‖ ≤ M/χ :=
      (le_div_iff₀ hχ).mpr ((mul_comm _ _).le.trans hTime)
    have hSb (i : Fin 3) : ‖H (0,axis i)‖ ≤ M/χ :=
      (le_div_iff₀ hχ).mpr ((mul_comm _ _).le.trans (hSpace i))
    have hSpaceNorm : ‖∑ i : Fin 3, p.2 i • H (0,axis i)‖ ≤ 3*(‖p‖*(M/χ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin 3, ‖p‖*(M/χ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_smul]
          exact mul_le_mul ((PiLp.norm_apply_le p.2 i).trans (norm_snd_le p))
            (hSb i) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by simp
    rw [hImage]
    calc
      _ ≤ ‖p.1 • H (1,0)‖+‖∑ i : Fin 3, p.2 i • H (0,axis i)‖ := norm_add_le _ _
      _ ≤ ‖p‖*(M/χ)+3*(‖p‖*(M/χ)) := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul (norm_fst_le p) hTb (norm_nonneg _) (norm_nonneg _)) hSpaceNorm
      _ = _ := by ring
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    exact WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) p
  have hS : ‖S‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) p
  have hProj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (P : AcousticFibre →L[ℝ] E) (hP : ‖P‖ ≤ 1) :
      χ*‖fderiv ℝ (P ∘ F) z‖ ≤ 4*M := by
    rw [(P.hasFDerivAt.comp z hF.hasFDerivAt).fderiv]
    calc
      _ ≤ χ*(‖P‖*‖H‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le P H) hχ.le
      _ ≤ χ*(1*(4*(M/χ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hP hHB (norm_nonneg _) zero_le_one) hχ.le
      _ = _ := by field_simp
  refine ⟨?_,?_,hProj L hL,hProj S hS⟩
  · rw [← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (F z)) hχ.le).trans hVal
  · exact (mul_le_mul_of_nonneg_left
      (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (F z)) hχ.le).trans hVal

end ChaplyginBlowup.Acoustic
