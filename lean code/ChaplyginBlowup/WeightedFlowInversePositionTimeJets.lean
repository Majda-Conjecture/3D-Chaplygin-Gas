import ChaplyginBlowup.ClosedSlabInverseFlowTimeRates
import ChaplyginBlowup.DerivativeWeightSpatialLpProduct

/-! The inverse position's first two time rates use one weighted velocity
factor and the spatial derivatives of the same inverse. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 9000000 in
/-- The product and fixed derivative shift in the closed inverse-position
equation, using physical weights only on the velocity and its time rate. -/
theorem inverseFlow_positionRate_weightedSlice :
    ∃ C : ℝ, 0 < C ∧ ∀ {A R P V W Wt : ℝ},
    0 ≤ A → 1 ≤ R → 0 ≤ P → 0 ≤ V → 0 ≤ W → 0 ≤ Wt →
    ∀ (Q : Space → Space →L[ℝ] Space) (v vt : Space → Space),
    ContDiff ℝ ∞ Q → ContDiff ℝ ∞ v → ContDiff ℝ ∞ vt →
    ∀ (μ : Measure Space) {p : ℝ≥0∞}, 1 ≤ p → ∀ χ : Space → ℝ, Continuous χ →
    (∀ m x, ‖iteratedFDeriv ℝ m Q x‖ ≤ P*weight m A R) →
    (∀ m x, ‖iteratedFDeriv ℝ m v x‖ ≤ V*weight m A R) →
    (∀ m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m v x) p μ ≤ ENNReal.ofReal (W*weight m A R)) →
    (∀ m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m vt x) p μ ≤ ENNReal.ofReal (Wt*weight m A R)) →
    let g (x : Space) := -(Q x (v x))
    let h (x : Space) := -(fderiv ℝ g x (v x))-Q x (vt x)
    let L := 3*P*V*R*Real.exp (C*(1+A))
    ∀ m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m g x) p μ ≤ ENNReal.ofReal (3*P*W*weight m A R) ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m h x) p μ ≤ ENNReal.ofReal ((3*L*W+3*P*Wt)*weight m (1+2*A) R) := by
  obtain ⟨C,hC,hShift⟩ := DerivativeWeight.lemma_3_4
  refine ⟨C*(2:ℝ)^16,by positivity,?_⟩
  intro A R P V W Wt hA hR hP hV hW hWt Q v vt hQ hv hvt μ p hp χ hχ hQn hvn hvw hvtw g h L
  let B : (Space →L[ℝ] Space) →L[ℝ] Space →L[ℝ] Space := ContinuousLinearMap.id ℝ _
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hR₀ := zero_le_one.trans hR
  have hg : ContDiff ℝ ∞ g := ((B.contDiff.comp hQ).clm_apply hv).neg
  have hg₁ : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hUp (m : ℕ) : weight m A R ≤ weight m (1+2*A) R := by
    unfold weight
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hA]) (by positivity))) (by positivity)
  have hgP (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m g x‖ ≤ 3*P*V*weight m A R := by
    change ‖iteratedFDeriv ℝ m (-(fun y => B (Q y) (v y))) x‖ ≤ _
    rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
    simpa only [iteratedFDerivWithin_univ,max_self] using
      norm_iteratedFDerivWithin_bilinear_le_weight B hB (mem_univ x) uniqueDiffOn_univ hQ.contDiffOn hv.contDiffOn
        hA hR₀ hR₀ hP hV (fun n => by simpa only [iteratedFDerivWithin_univ] using hQn n x)
        (fun n => by simpa only [iteratedFDerivWithin_univ] using hvn n x) m
  have hgJac (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m (fderiv ℝ g) x‖ ≤ L*weight m (1+2*A) R := by
    have hCost := (hShift m 1 A 0 R 1 hA le_rfl hR (by norm_num) le_rfl).1
    have hCost' : weight (m+1) A R ≤ R*Real.exp ((C*(2:ℝ)^16)*(1+A))*weight m (1+2*A) R := by
      have hExp : C*(1+A+0)*(1+((1:ℕ):ℝ))^16*((1:ℝ)⁻¹)^15 = C*(2:ℝ)^16*(1+A) := by
        rw [show (1:ℝ)+((1:ℕ):ℝ) = 2 by norm_num,inv_one,one_pow,mul_one,add_zero]
        ring
      have hA' : A+(1+A+0) = 1+2*A := by ring
      simpa only [zero_mul,Real.exp_zero,one_mul,pow_one,hExp,hA'] using hCost
    rw [norm_iteratedFDeriv_fderiv]
    exact (hgP (m+1) x).trans ((mul_le_mul_of_nonneg_left hCost' (by positivity)).trans_eq (by dsimp only [L]; ring))
  intro m
  have hgW := eLpNorm_iteratedFDeriv_bilinear_le_weight B hB hQ hv μ hp χ hχ hA hR₀ hP hW hQn hvw m
  refine ⟨?_,?_⟩
  · change eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (-(fun y => B (Q y) (v y))) x) p μ ≤ _
    simp only [iteratedFDeriv_neg,Pi.neg_apply,smul_neg]
    change eLpNorm (-(fun x => χ x • iteratedFDeriv ℝ m (fun y => B (Q y) (v y)) x)) p μ ≤ _
    rw [eLpNorm_neg]
    exact hgW
  · have hWt' (n : ℕ) := (hvtw n).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hUp n) hWt))
    have hW' (n : ℕ) := (hvw n).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hUp n) hW))
    have hQ' (n : ℕ) (x : Space) := (hQn n x).trans (mul_le_mul_of_nonneg_left (hUp n) hP)
    have hA' : 0 ≤ 1+2*A := by positivity
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    let F (x : Space) := B (fderiv ℝ g x) (v x)
    let G (x : Space) := B (Q x) (vt x)
    have hF : ContDiff ℝ ∞ F := (B.contDiff.comp hg₁).clm_apply hv
    have hG : ContDiff ℝ ∞ G := (B.contDiff.comp hQ).clm_apply hvt
    have hFcap := eLpNorm_iteratedFDeriv_bilinear_le_weight B hB hg₁ hv μ hp χ hχ hA' hR₀ hL hW hgJac hW' m
    have hGcap := eLpNorm_iteratedFDeriv_bilinear_le_weight B hB hQ hvt μ hp χ hχ hA' hR₀ hP hWt hQ' hWt' m
    have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
    have hFmeas : AEStronglyMeasurable (fun x => χ x • iteratedFDeriv ℝ m F x) μ :=
      (hχ.smul (hF.continuous_iteratedFDeriv hm)).aestronglyMeasurable
    have hGmeas : AEStronglyMeasurable (fun x => χ x • iteratedFDeriv ℝ m G x) μ :=
      (hχ.smul (hG.continuous_iteratedFDeriv hm)).aestronglyMeasurable
    have hh : (fun x => χ x • iteratedFDeriv ℝ m h x) =
        -(fun x => χ x • iteratedFDeriv ℝ m F x)-(fun x => χ x • iteratedFDeriv ℝ m G x) := by
      have he : h = -F-G := rfl
      have hDiff : iteratedFDeriv ℝ m (-F-G) = iteratedFDeriv ℝ m (-F)-iteratedFDeriv ℝ m G :=
        iteratedFDeriv_sub (f := -F) (g := G) (hF.neg.of_le hm) (hG.of_le hm)
      rw [he,hDiff,iteratedFDeriv_neg]
      exact funext fun x => by simp only [Pi.sub_apply,Pi.neg_apply,smul_sub,smul_neg]
    rw [hh]
    calc
      _ ≤ eLpNorm (fun x => χ x • iteratedFDeriv ℝ m F x) p μ+
          eLpNorm (fun x => χ x • iteratedFDeriv ℝ m G x) p μ := by
        simpa only [eLpNorm_neg] using eLpNorm_sub_le hFmeas.neg hGmeas hp
      _ ≤ _ := (add_le_add hFcap hGcap).trans_eq (by
        have h1 : 0 ≤ 3*L*W*weight m (1+2*A) R := by unfold weight; positivity
        have h2 : 0 ≤ 3*P*Wt*weight m (1+2*A) R := by unfold weight; positivity
        rw [← ENNReal.ofReal_add h1 h2]
        congr 1
        ring)

set_option maxHeartbeats 9000000 in
theorem closedSlabFlow_inversePositionTimeJets_of_weighted_data :
    ∃ C : ℝ, 0 < C ∧ ∀ {T A R P V W Wt : ℝ},
    (hT : 0 < T) → 0 ≤ A → 1 ≤ R → 0 ≤ P → 0 ≤ V → 0 ≤ W → 0 ≤ Wt →
    ∀ (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space), ContDiff ℝ 2 v →
    ∀ (μ : Measure Space) {p : ℝ≥0∞}, 1 ≤ p → ∀ χ : Space → ℝ, Continuous χ →
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let Q := velocityJacobian Y
    let vt := directional (1,0) v
    let g (z : SpaceTime) := -(Q z (v z))
    let h (z : SpaceTime) := -(velocityJacobian g z (v z))-Q z (vt z)
    let L := 3*P*V*R*Real.exp (C*(1+A))
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ 1 Y S → ContDiffOn ℝ 1 Q S →
    (∀ t : I, Differentiable ℝ (Φ t : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => vt (t,x))) →
    (∀ (t : I) m x, ‖iteratedFDeriv ℝ m (fun y => Q (t,y)) x‖ ≤ P*weight m A R) →
    (∀ (t : I) m x, ‖iteratedFDeriv ℝ m (fun y => v (t,y)) x‖ ≤ V*weight m A R) →
    (∀ (t : I) m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => v (t,y)) x) p μ ≤ ENNReal.ofReal (W*weight m A R)) →
    (∀ (t : I) m, eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => vt (t,y)) x) p μ ≤ ENNReal.ofReal (Wt*weight m A R)) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => Y (s,x)) (g (t,x)) I t ∧
      HasDerivWithinAt (fun s => g (s,x)) (h (t,x)) I t) ∧
    ∀ (t : I) m,
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => g (t,y)) x) p μ ≤ ENNReal.ofReal (3*P*W*weight m A R) ∧
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => h (t,y)) x) p μ ≤
        ENNReal.ofReal ((3*L*W+3*P*Wt)*weight m (1+2*A) R) := by
  obtain ⟨C,hC,hProducts⟩ := inverseFlow_positionRate_weightedSlice
  refine ⟨C,hC,?_⟩
  intro T A R P V W Wt hT hA hR hP hV hW hWt Φ v hv μ p hp χ hχ I S X Y Q vt g h L
    hFlow hY hCQ hXs hYs hVs hQn hVn hVw hVtw
  refine ⟨ClosedSlabFlowRegularity.inverse_position_time_rates hT Φ v hv hFlow hY hCQ hXs
    (fun t => (hYs t).differentiable (by simp)),?_⟩
  intro t m
  exact hProducts hA hR hP hV hW hWt (fun x => Q (t,x)) (fun x => v (t,x)) (fun x => vt (t,x))
    ((hYs t).fderiv_right (by simp)) (hVs t).1 (hVs t).2 μ hp χ hχ (hQn t) (hVn t) (hVw t) (hVtw t) m

end ChaplyginBlowup.Acoustic
