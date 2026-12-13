import ChaplyginBlowup.ClosedSlabFlowSecondTimeRates
import ChaplyginBlowup.DerivativeWeightSpatialLpProduct

/-! The two time rates of each shifted Jacobian retain the full forward
and inverse Jacobians, with one weighted physical factor in each product. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private theorem weightedMatrixJet_add {L M : Space → Space →L[ℝ] Space}
    (hL : ContDiff ℝ ∞ L) (hM : ContDiff ℝ ∞ M) (χ : Space → ℝ) (hχ : Continuous χ)
    (μ : Measure Space) {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ) :
    eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (L+M) x) p μ ≤
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m L x) p μ+
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m M x) p μ := by
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [iteratedFDeriv_add (hL.of_le hm) (hM.of_le hm)]
  simp only [Pi.add_apply,smul_add]
  exact eLpNorm_add_le (hχ.smul (hL.continuous_iteratedFDeriv hm)).aestronglyMeasurable
    (hχ.smul (hM.continuous_iteratedFDeriv hm)).aestronglyMeasurable hp

set_option maxHeartbeats 13000000 in
theorem closedSlabFlow_jacobianTimeJets_of_weighted_data
    {T : ℝ} {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v) (hv : ContDiff ℝ 2 v)
    (μ : Measure Space) {p : ℝ≥0∞} (hp : 1 ≤ p) (χ : Space → ℝ) (hχ : Continuous χ)
    {A R B B₀ B₁ D₁ D₂ : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀)
    (hB₁ : 0 ≤ B₁) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    let I := Icc (0:ℝ) T
    let M := velocityJacobian v ∘ flowLift X
    let N := materialDerivative v (velocityJacobian v) ∘ flowLift X
    let F := velocityJacobian X
    let G := inverseFlowJacobian X
    let F₁ (z : SpaceTime) := M z*F z
    let F₂ (z : SpaceTime) := (N z+M z*M z)*F z
    let G₁ (z : SpaceTime) := -(G z*M z)
    let G₂ (z : SpaceTime) := G z*(M z*M z-N z)
    (∀ t : I, ContDiff ℝ ∞ (fun x => M (t,x)) ∧ ContDiff ℝ ∞ (fun x => N (t,x)) ∧
      ContDiff ℝ ∞ (fun x => F (t,x)) ∧ ContDiff ℝ ∞ (fun x => G (t,x))) →
    (∀ (t : I) m x, ‖iteratedFDeriv ℝ m (fun y => M (t,y)) x‖ ≤ B*weight m A R) →
    (∀ (t : I) m x, ‖iteratedFDeriv ℝ m (fun y => F (t,y)) x‖ ≤ D₁*weight m A R) →
    (∀ (t : I) m x, ‖iteratedFDeriv ℝ m (fun y => G (t,y)) x‖ ≤ D₂*weight m A R) →
    (∀ (t : I) m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => M (t,y)) x) p μ ≤ ENNReal.ofReal (B₀*weight m A R)) →
    (∀ (t : I) m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => N (t,y)) x) p μ ≤ ENNReal.ofReal (B₁*weight m A R)) →
    (∀ (t : I) x,
      HasDerivWithinAt (fun s => F (s,x)-1) (F₁ (t,x)) I t ∧ HasDerivWithinAt (fun s => F₁ (s,x)) (F₂ (t,x)) I t ∧
      HasDerivWithinAt (fun s => G (s,x)-1) (G₁ (t,x)) I t ∧ HasDerivWithinAt (fun s => G₁ (s,x)) (G₂ (t,x)) I t) ∧
    ∀ (t : I) m,
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => F₁ (t,y)) x) p μ ≤ ENNReal.ofReal (3*D₁*B₀*weight m A R) ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => F₂ (t,y)) x) p μ ≤ ENNReal.ofReal (3*D₁*(B₁+3*B*B₀)*weight m A R) ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => G₁ (t,y)) x) p μ ≤ ENNReal.ofReal (3*D₂*B₀*weight m A R) ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => G₂ (t,y)) x) p μ ≤ ENNReal.ofReal (3*D₂*(3*B*B₀+B₁)*weight m A R) := by
  intro I M N F G F₁ F₂ G₁ G₂ hS hM hF hG hMW hNW
  refine ⟨?_,?_⟩
  · intro t x
    obtain ⟨_,_,hF₂,hG₂⟩ := hFlow.second_time_rates hv t x
    have hF₁ := hFlow.jacobian_rate t x
    have hG₁ := inverseFlowJacobian_hasDerivWithinAt_of_jacobian hF₁ (hFlow.jacobian_isUnit t x)
    exact ⟨hF₁.sub_const 1,hF₂,hG₁.sub_const 1,hG₂⟩
  · intro t m
    let L (x : Space) := M (t,x)
    let U (x : Space) := N (t,x)
    let P (x : Space) := F (t,x)
    let Q (x : Space) := G (t,x)
    let Bmul := compL ℝ Space Space Space
    have hBmul : ‖Bmul‖ ≤ 1 := norm_compL_le ℝ Space Space Space
    have hBflip : ‖Bmul.flip‖ ≤ 1 := by rw [opNorm_flip]; exact hBmul
    obtain ⟨hLs,hUs,hPs,hQs⟩ := hS t
    let LL (x : Space) := L x*L x
    have hLL : ContDiff ℝ ∞ LL := by
      change ContDiff ℝ ∞ (fun x => Bmul (L x) (L x))
      exact (Bmul.contDiff.comp hLs).clm_apply hLs
    have hLLw (n : ℕ) := eLpNorm_iteratedFDeriv_bilinear_le_weight Bmul hBmul hLs hLs μ hp χ hχ
      hA hR hB hB₀ (hM t) (hMW t) n
    have hW (n : ℕ) : 0 ≤ weight n A R := by unfold weight; positivity
    have hPlus (n : ℕ) : eLpNorm (fun x => χ x • iteratedFDeriv ℝ n (U+LL) x) p μ ≤
        ENNReal.ofReal ((B₁+3*B*B₀)*weight n A R) := by
      refine (weightedMatrixJet_add hUs hLL χ hχ μ hp n).trans ((add_le_add (hNW t n) (hLLw n)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg hB₁ (hW n)) (mul_nonneg (by positivity) (hW n))]
      congr 1
      ring
    have hMinus (n : ℕ) : eLpNorm (fun x => χ x • iteratedFDeriv ℝ n (LL-U) x) p μ ≤
        ENNReal.ofReal ((3*B*B₀+B₁)*weight n A R) := by
      rw [sub_eq_add_neg]
      have hNeg : eLpNorm (fun x => χ x • iteratedFDeriv ℝ n (-U) x) p μ ≤ ENNReal.ofReal (B₁*weight n A R) := by
        simp only [iteratedFDeriv_neg,Pi.neg_apply,smul_neg]
        change eLpNorm (-(fun x => χ x • iteratedFDeriv ℝ n U x)) p μ ≤ _
        rw [eLpNorm_neg]
        exact hNW t n
      refine (weightedMatrixJet_add hLL hUs.neg χ hχ μ hp n).trans ((add_le_add (hLLw n) hNeg).trans_eq ?_)
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (hW n)) (mul_nonneg hB₁ (hW n))]
      congr 1
      ring
    refine ⟨?_,?_,?_,?_⟩
    · exact eLpNorm_iteratedFDeriv_bilinear_le_weight Bmul.flip hBflip hPs hLs μ hp χ hχ
        hA hR hD₁ hB₀ (hF t) (hMW t) m
    · exact eLpNorm_iteratedFDeriv_bilinear_le_weight Bmul.flip hBflip hPs (hUs.add hLL) μ hp χ hχ
        hA hR hD₁ (by positivity) (hF t) hPlus m
    · have hBound := eLpNorm_iteratedFDeriv_bilinear_le_weight Bmul hBmul hQs hLs μ hp χ hχ
        hA hR hD₂ hB₀ (hG t) (hMW t) m
      change eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (-(fun y => Bmul (Q y) (L y))) x) p μ ≤ _
      simp only [iteratedFDeriv_neg,Pi.neg_apply,smul_neg]
      change eLpNorm (-(fun x => χ x • iteratedFDeriv ℝ m (fun y => Bmul (Q y) (L y)) x)) p μ ≤ _
      rw [eLpNorm_neg]
      exact hBound
    · exact eLpNorm_iteratedFDeriv_bilinear_le_weight Bmul hBmul hQs (hLL.sub hUs) μ hp χ hχ
        hA hR hD₂ (by positivity) (hG t) hMinus m

end ChaplyginBlowup.Acoustic
