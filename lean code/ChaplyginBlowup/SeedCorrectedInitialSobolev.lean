import ChaplyginBlowup.SobolevData
import ChaplyginBlowup.SeedFrequencyParameters

/-! Initial Sobolev smallness with the exact nonlinear correction.
The seed need only have a Plancherel transform. The compact-support
initial-data transform may be used after the far-field gluing. -/

noncomputable section

open MeasureTheory FourierTransform
open scoped ContDiff ENNReal FourierTransform

namespace ChaplyginBlowup.Sobolev

def HasNormAtMost (s : ℝ) (f : Space → ℝ) (B : ℝ) : Prop :=
  ∃ U V : SpatialL2, (U : Space → ℂ) =ᵐ[volume] (fun x => (f x : ℂ)) ∧
    IsWeightedTransform s U V ∧ ‖V‖ ≤ B

theorem HasNormAtMost.mono_budget {s A B : ℝ} {f : Space → ℝ}
    (h : HasNormAtMost s f A) (hAB : A ≤ B) : HasNormAtMost s f B := by
  obtain ⟨U,V,hU,hV,hA⟩ := h
  exact ⟨U,V,hU,hV,hA.trans hAB⟩

theorem HasNormAtMost.add {s A B : ℝ} {f g : Space → ℝ}
    (hf : HasNormAtMost s f A) (hg : HasNormAtMost s g B) :
    HasNormAtMost s (f+g) (A+B) := by
  obtain ⟨U,V,hU,hV,hA⟩ := hf
  obtain ⟨W,Z,hW,hZ,hB⟩ := hg
  refine ⟨U+W,V+Z,?_,?_,(norm_add_le V Z).trans (add_le_add hA hB)⟩
  · filter_upwards [hU,hW,Lp.coeFn_add U W] with x hu hw he
    rw [he,Pi.add_apply,hu,hw]
    exact (Complex.ofReal_add (f x) (g x)).symm
  · have h : 𝓕 (U+W) = 𝓕 U+𝓕 W := (fourierCLM ℂ SpatialL2).map_add U W
    rw [IsWeightedTransform,h]
    filter_upwards [hV,hZ,Lp.coeFn_add V Z,Lp.coeFn_add (𝓕 U) (𝓕 W)] with ξ hv hz hL hR
    rw [hL,hR,Pi.add_apply,Pi.add_apply,hv,hz,smul_add]

theorem hasNormAtMost_of_compact_hsSq_half_le {s B : ℝ} {f : Space → ℝ} (hB : 0 ≤ B)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : (hsSq s f)^(1/2:ℝ) ≤ ENNReal.ofReal B) : HasNormAtMost s f B := by
  obtain ⟨U,V,hU,hV,hNorm⟩ := exists_weighted_transform_of_compact s hf hc
  refine ⟨U,V,hU,hV,?_⟩
  have hEq : (hsSq s f)^(1/2:ℝ) = ENNReal.ofReal ‖V‖ := by
    rw [← ENNReal.ofReal_toReal (hsSq_lt_top s hf hc).ne,← hNorm,
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
  rw [hEq] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

end ChaplyginBlowup.Sobolev

namespace ChaplyginBlowup.Seed

open Sobolev Acoustic

set_option maxHeartbeats 6500000 in
theorem correctedSeed_initialSobolev_of_profile_bounds
    {s η μ freq R Rwt X cost A : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hFreq : 1 ≤ freq) (hR : 0 < R) (hRwt : 1 ≤ Rwt)
    (hRatio : s/R ≤ η/(1+η)) (hRel : freq = μ^(-1/R))
    (hCost : X^cost ≤ freq^(1/10:ℝ)) (hA : 0 ≤ A)
    (base osc corr : Fin 3 → Space → ℝ) (c ρ : Space → ℝ)
    (hρ : ρ = fun x => (c x)⁻¹)
    (hB : ∀ i, HasNormAtMost s (base i) (A*μ))
    (hV : ∀ i, HasNormAtMost s (osc i) (A*(X^cost*(μ*freq^(s-1)))))
    (hZ : ∀ i, HasNormAtMost s (corr i) (A*(μ^2*freq⁻¹/Rwt)))
    (hC : HasNormAtMost s (fun x => (c x)⁻¹-1) (A*(X^cost*(μ^2*freq^(s-2))))) :
    let P := X^cost
    let E := μ^2*freq⁻¹/Rwt
    let w (i : Fin 3) := base i+osc i+corr i
    ∃ U V : Fin 3 → SpatialL2, ∃ p q : SpatialL2,
      (∀ i, (U i : Space → ℂ) =ᵐ[volume] (fun x => (w i x : ℂ)) ∧
        IsWeightedTransform s (U i) (V i)) ∧
      (p : Space → ℂ) =ᵐ[volume] (fun x => ((ρ x-1 : ℝ) : ℂ)) ∧
      IsWeightedTransform s p q ∧
      Real.sqrt (∑ i, ‖V i‖^2) + ‖q‖ ≤ 18*A*μ^(1/(1+η)) := by
  intro P E w
  have h₁ : ∀ i, HasNormAtMost s (w i) (A*μ+A*(P*(μ*freq^(s-1)))+A*E) :=
    fun i => ((hB i).add (hV i)).add (hZ i)
  choose U V hU hVRep hVNorm using h₁
  obtain ⟨p,q,hP,hQ,hQNorm⟩ := hC
  refine ⟨U,V,p,q,fun i => ⟨hU i,hVRep i⟩,hρ ▸ hP,hQ,?_⟩
  let L := A*μ+A*(P*(μ*freq^(s-1)))+A*E
  let M := A*(P*(μ^2*freq^(s-2)))
  have hL : 0 ≤ L := (norm_nonneg (V 0)).trans (hVNorm 0)
  have hM : 0 ≤ M := (norm_nonneg q).trans hQNorm
  have hNorm : ∑ i : Fin 3, ‖V i‖^2 ≤ (3*L)^2 := calc
    _ ≤ ∑ _ : Fin 3, L^2 := Finset.sum_le_sum
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hVNorm i) _)
    _ = 3*L^2 := by simp
    _ ≤ _ := by nlinarith only [sq_nonneg L]
  have hVel : Real.sqrt (∑ i, ‖V i‖^2) ≤ 3*L := by
    exact (Real.sqrt_le_sqrt hNorm).trans_eq (Real.sqrt_sq (by positivity))
  have hAll := mul_le_mul_of_nonneg_left
    (seed_initial_size_le hFreq hμ hμ₁ hRwt hs hη hR hRatio hRel hCost) (show 0 ≤ 3*A by positivity)
  calc
    _ ≤ 3*L+M := add_le_add hVel hQNorm
    _ ≤ 3*(L+M) := by linarith only [hM]
    _ = (3*A)*(μ+X^cost*(μ*freq^(s-1)+μ^2*freq^(s-2))+μ^2*freq⁻¹/Rwt) := by
      dsimp only [L,M,P,E]
      ring
    _ ≤ _ := hAll.trans_eq (by ring)

end ChaplyginBlowup.Seed
