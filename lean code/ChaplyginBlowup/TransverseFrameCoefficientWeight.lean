import ChaplyginBlowup.DerivativeWeightRingInverseRecurrence
import ChaplyginBlowup.DerivativeWeightProduct
import ChaplyginBlowup.GramInverseFrameBound

/-! Quantitative derivative bounds for the actual frame projection and
normalized generator. The inverse constant comes from the fiber bound. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Variational DerivativeWeight

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 13000000 in
theorem transverseFrame_projection_generator_iteratedFDerivWithin_le_weight
    {O : Set D} (hO : IsOpen O) {x : D} (hx : x ∈ O)
    (Q Q₁ : D → E →L[ℝ] F) (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    {Kf A r C C₁ : ℝ} (hKf : 0 < Kf) (hA : 0 ≤ A) (hr : 0 < r) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hFiber : ∀ y ∈ O, ∀ z, ‖z‖ ≤ Kf*‖Q y z‖)
    (hQJet : ∀ m, ‖iteratedFDerivWithin ℝ m Q O x‖ ≤ C*weight m A r)
    (hQ₁Jet : ∀ m, ‖iteratedFDerivWithin ℝ m Q₁ O x‖ ≤ C₁*weight m A r) :
    let P (y : D) := (Ring.inverse (gramOperator (Q y))).comp (Q y).adjoint
    let B (y : D) := -(2:ℝ) • (P y).comp (Q₁ y)
    let R := 2*r*(1+3*Kf^2*C^2)
    let Cproj := 6*Kf^2*C
    ContDiffOn ℝ ∞ P O ∧ ContDiffOn ℝ ∞ B O ∧
    ∀ m, ‖iteratedFDerivWithin ℝ m P O x‖ ≤ Cproj*weight m A R ∧
      ‖iteratedFDerivWithin ℝ m B O x‖ ≤ (6*Cproj*C₁)*weight m A R := by
  intro P B R Cproj
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let Qadj := adj ∘ Q
  let G (y : D) := gramOperator (Q y)
  let N (y : D) := Ring.inverse (G y)
  have hRr : r ≤ R := by
    change r ≤ 2*r*(1+3*Kf^2*C^2)
    have hBudget : 0 ≤ 3*Kf^2*C^2 := by positivity
    have hRadius : 1 ≤ 2*(1+3*Kf^2*C^2) := by linarith only [hBudget]
    calc
      r = r*1 := (mul_one _).symm
      _ ≤ r*(2*(1+3*Kf^2*C^2)) := mul_le_mul_of_nonneg_left hRadius hr.le
      _ = _ := by ring
  have hR : 0 ≤ R := hr.le.trans hRr
  have hRP : 0 ≤ Cproj := by dsimp only [Cproj]; positivity
  have hAdj : ContDiffOn ℝ ∞ Qadj O := adj.contDiff.comp_contDiffOn hQ
  have hAdjNorm : ‖adj‖ ≤ 1 := adj.opNorm_le_bound zero_le_one fun F₀ => by
    change ‖F₀.adjoint‖ ≤ 1*‖F₀‖
    simp
  have hAdjJet (m : ℕ) : ‖iteratedFDerivWithin ℝ m Qadj O x‖ ≤ C*weight m A r := by
    have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
    rw [show Qadj = adj ∘ Q by rfl, adj.iteratedFDerivWithin_comp_left (hQ x hx) hO.uniqueDiffOn hx hm]
    exact (adj.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hAdjNorm).trans (hQJet m))
  have hG : ContDiffOn ℝ ∞ G O := hAdj.clm_comp hQ
  have hGramJet (m : ℕ) : ‖iteratedFDerivWithin ℝ m G O x‖ ≤ (3*C^2)*weight m A r := by
    have hb := norm_iteratedFDerivWithin_bilinear_le_weight (compL ℝ E F E) (norm_compL_le ℝ E F E)
      hx hO.uniqueDiffOn hAdj hQ hA hr.le hr.le hC hC hAdjJet hQJet m
    have he : 3*C*C*weight m A (max r r) = 3*C^2*weight m A r := by rw [max_self]; ring
    exact hb.trans_eq he
  have hIsUnit (y : D) (hy : y ∈ O) : IsUnit (G y) :=
    (gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q y) hKf (hFiber y hy)).1
  have hNbound : ‖N x‖ ≤ Kf^2 :=
    (gramOperator_isUnit_and_inverse_norm_le_of_frameBound (Q x) hKf (hFiber x hx)).2
  have hN : ContDiffOn ℝ ∞ N O := by
    intro y hy
    obtain ⟨u,hu⟩ := hIsUnit y hy
    have hi := contDiffAt_ringInverse (𝕜 := ℝ) (R := E →L[ℝ] E) (n := ∞) u
    have hi' : ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (G y) := hu ▸ hi
    exact hi'.comp_contDiffWithinAt y (hG y hy)
  have hNJet (m : ℕ) : ‖iteratedFDerivWithin ℝ m N O x‖ ≤ (2*Kf^2)*weight m A R := by
    have hb := norm_iteratedFDerivWithin_ringInverse_le_weight_recurrence hO.uniqueDiffOn hx G hG hIsUnit
      hA (show 0 ≤ 3*C^2 by positivity) (sq_nonneg Kf) hr hNbound (fun j _ => hGramJet j) m
    have he : 2*r*(1+Kf^2*(3*C^2)) = R := by dsimp only [R]; ring
    rw [he] at hb
    refine hb.trans ?_
    have hOne : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := norm_id_le
    have hmR : 0 ≤ weight m A R := by unfold weight; positivity
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hOne (by positivity)).trans_eq (mul_one _)) hmR
  have hP : ContDiffOn ℝ ∞ P O := hN.clm_comp hAdj
  have hBP : ContDiffOn ℝ ∞ (fun y => (P y).comp (Q₁ y)) O := hP.clm_comp hQ₁
  have hPJet (m : ℕ) : ‖iteratedFDerivWithin ℝ m P O x‖ ≤ Cproj*weight m A R := by
    have hb := norm_iteratedFDerivWithin_bilinear_le_weight (compL ℝ F E E) (norm_compL_le ℝ F E E)
      hx hO.uniqueDiffOn hN hAdj hA hR hr.le (show 0 ≤ 2*Kf^2 by positivity) hC hNJet hAdjJet m
    have he : 3*(2*Kf^2)*C*weight m A (max R r) = Cproj*weight m A R := by
      rw [max_eq_left hRr]
      dsimp only [Cproj]
      ring
    exact hb.trans_eq he
  refine ⟨hP,hBP.const_smul (-(2:ℝ)),fun m => ⟨hPJet m,?_⟩⟩
  have hb := norm_iteratedFDerivWithin_bilinear_le_weight (compL ℝ E F E) (norm_compL_le ℝ E F E)
    hx hO.uniqueDiffOn hP hQ₁ hA hR hr.le hRP hC₁ hPJet hQ₁Jet m
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  change ‖iteratedFDerivWithin ℝ m ((-(2:ℝ)) • fun y => (P y).comp (Q₁ y)) O x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hBP x hx).of_le hm) hO.uniqueDiffOn hx,norm_smul,
    norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq ?_
  rw [max_eq_left hRr]
  ring

end ChaplyginBlowup.Ray
