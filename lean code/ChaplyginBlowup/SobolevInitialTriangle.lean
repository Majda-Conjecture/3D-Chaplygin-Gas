import ChaplyginBlowup.SobolevData

/-! The triangle inequality for the normalized Fourier initial norm
uses the true weighted spatial Hilbert representatives. -/

noncomputable section

open Filter MeasureTheory FourierTransform
open scoped ENNReal ContDiff FourierTransform

namespace ChaplyginBlowup

private theorem initialNorm_eq_weightedL2 {s : ℝ} {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {q : Sobolev.SpatialL2}
    (hq : ‖q‖^2 = (hsSq s f).toReal) :
    (hsSq s f)^(1/2:ℝ) = ENNReal.ofReal ‖q‖ := by
  calc
    _ = (ENNReal.ofReal (‖q‖^2))^(1/2:ℝ) := by
      rw [hq,ENNReal.ofReal_toReal (hsSq_lt_top s hf hc).ne]
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ‖q‖) (by norm_num),
        ← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg q)]

theorem hsSq_half_add_le {s : ℝ} {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (hsSq s (f+g))^(1/2:ℝ) ≤ (hsSq s f)^(1/2:ℝ)+(hsSq s g)^(1/2:ℝ) := by
  obtain ⟨U,V,hU,hV,hNorm⟩ := Sobolev.exists_weighted_transform_of_compact s (hf.add hg) (hfc.add hgc)
  obtain ⟨Uf,Vf,hUf,hVf,hfNorm⟩ := Sobolev.exists_weighted_transform_of_compact s hf hfc
  obtain ⟨Ug,Vg,hUg,hVg,hgNorm⟩ := Sobolev.exists_weighted_transform_of_compact s hg hgc
  have hEqU : U = Uf+Ug := by
    apply Lp.ext
    filter_upwards [hU,hUf,hUg,Lp.coeFn_add Uf Ug] with x h h₁ h₂ ha
    rw [h,ha]
    simp only [Pi.add_apply,h₁,h₂,Complex.ofReal_add]
  have hF : 𝓕 U = 𝓕 Uf+𝓕 Ug := by
    rw [hEqU]
    exact (fourierCLM ℂ Sobolev.SpatialL2).map_add _ _
  have hEqV : V = Vf+Vg := by
    rw [Sobolev.IsWeightedTransform,hF] at hV
    apply Lp.ext
    filter_upwards [hV,hVf,hVg,Lp.coeFn_add Vf Vg,Lp.coeFn_add (𝓕 Uf) (𝓕 Ug)] with x h h₁ h₂ ha hfa
    rw [h,ha,hfa]
    simp only [Pi.add_apply,h₁,h₂,smul_add]
  change (hsSq s (fun x => f x+g x))^(1/2:ℝ) ≤ _
  rw [initialNorm_eq_weightedL2 (hf.add hg) (hfc.add hgc) hNorm,
    initialNorm_eq_weightedL2 hf hfc hfNorm,initialNorm_eq_weightedL2 hg hgc hgNorm,
    ← ENNReal.ofReal_add (norm_nonneg Vf) (norm_nonneg Vg),hEqV]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

theorem hsSq_half_const_mul (a s : ℝ) (f : Space → ℝ) :
    (hsSq s (fun x => a*f x))^(1/2:ℝ) = ENNReal.ofReal |a| * (hsSq s f)^(1/2:ℝ) := by
  rw [hsSq_const_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg a) (by norm_num),← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs]

/-- A finite sum of smooth compact initial profiles retains the triangle
bound at the original real Sobolev order. -/
theorem hsSq_half_finset_sum_le {ι : Type*} (s : ℝ) (S : Finset ι) (F : ι → Space → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hC : ∀ i, HasCompactSupport (F i)) :
    let G := ∑ i ∈ S, F i
    ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (hsSq s G)^(1/2:ℝ) ≤ ∑ i ∈ S, (hsSq s (F i))^(1/2:ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hZero : hsSq s (0 : Space → ℝ) = 0 := by simp [hsSq,fourier]
    simp only [Finset.sum_empty,hZero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),le_refl,
      and_true]
    exact ⟨contDiff_const,HasCompactSupport.zero⟩
  | insert a S ha ih =>
    dsimp only at ih ⊢
    simp only [Finset.sum_insert ha]
    refine ⟨(hF a).add ih.1,(hC a).add ih.2.1,?_⟩
    exact (hsSq_half_add_le (hF a) ih.1 (hC a) ih.2.1).trans (add_le_add le_rfl ih.2.2)

end ChaplyginBlowup
