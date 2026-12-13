import ChaplyginBlowup.SeedBaseFourierSobolev
import ChaplyginBlowup.SeedBaseGevreyEnergy
import ChaplyginBlowup.SobolevOrderReduction
import ChaplyginBlowup.SobolevData

/-! The actual divergence-free seed datum has a uniform normalized
initial Fourier norm, at every fixed real order. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 2500000 in
theorem exists_initial_seedBase_hsSq_bound (s : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 2 ≤ X → ∀ (μ : ℝ) (i : Fin 3),
      hsSq s (fun x => μ*(seedBaseField X x i)) ≤ ENNReal.ofReal ((μ*A)^2) := by
  obtain ⟨m,hm⟩ := exists_nat_ge s
  obtain ⟨A,R,hA,_,hG⟩ := exists_seedBaseArraySobolevSize_gevrey m
  refine ⟨A+1,add_pos_of_nonneg_of_pos hA zero_lt_one,?_⟩
  intro X hX μ i
  obtain ⟨J,G,hJ,hNorm⟩ := exists_seedBaseArraySobolevSize_fourier X hX m 0
  let w : Fin 0 → Fin 3 := fun _ => 0
  let f (x : Space) := seedBaseField X x i
  have hf : ContDiff ℝ ∞ f := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
    (seedBaseField_contDiff X)
  have hfc : HasCompactSupport f := (seedBaseField_compactSupport X).comp_left
    (g := fun z : Space => z i) rfl
  obtain ⟨U,V,hU,hV,hVn⟩ := Sobolev.exists_weighted_transform_of_compact m hf hfc
  have he (x : Space) : (iteratedFDeriv ℝ 0 f x) (fun j => axis (w j)) = f x := by
    simp [iteratedFDeriv_zero_apply]
  have hRep : (J w i : Space → ℂ) =ᵐ[volume] fun x => Complex.ofReal (f x) :=
    (hJ w i).1.trans (Eventually.of_forall fun x => congrArg Complex.ofReal (he x))
  have hSame : U = J w i := Lp.ext (hU.trans hRep.symm)
  rw [hSame] at hV
  have hSameG : V = G w i := Lp.ext (hV.trans ((hJ w i).2).symm)
  have ha : seedBaseArraySobolevSize X m 0 ≤ A := by simpa using hG X hX 0
  have hGnorm : ‖G w i‖^2 ≤ A^2 := calc
    _ ≤ ∑ j : Fin 3, ‖G w j‖^2 := single_le_sum (f := fun j => ‖G w j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ ∑ a : Fin 0 → Fin 3, ∑ j : Fin 3, ‖G a j‖^2 :=
      single_le_sum (f := fun a => ∑ j : Fin 3, ‖G a j‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ w)
    _ = (seedBaseArraySobolevSize X m 0)^2 := by
      rw [hNorm,Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
  have hF : hsSq m f ≤ ENNReal.ofReal (A^2) := by
    rw [← ENNReal.ofReal_toReal (hsSq_lt_top m hf hfc).ne,← hVn,hSameG]
    exact ENNReal.ofReal_le_ofReal hGnorm
  change hsSq s (fun x => μ*f x) ≤ _
  rw [hsSq_const_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg μ)]
  have hA₁ : A^2 ≤ (A+1)^2 := pow_le_pow_left₀ hA (le_add_of_nonneg_right zero_le_one) 2
  exact mul_le_mul' le_rfl ((hsSq_mono_order hm f).trans (hF.trans (ENNReal.ofReal_le_ofReal hA₁)))

end ChaplyginBlowup.Seed
