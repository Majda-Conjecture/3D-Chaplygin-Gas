import ChaplyginBlowup.SeedRadialWeightGevrey
import ChaplyginBlowup.DerivativeWeightLpProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Multiply by the actual weight before taking derivatives on the
spatial-angular cylinder. Spatial support avoids a volume cost. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap ChaplyginBlowup.DerivativeWeight
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 10000000 in
theorem eLpNorm_iteratedFDeriv_weightedProfile_le {a R r H L : ℝ}
    (ha : a/2 ∈ Icc (0:ℝ) 1) (hR : 0 < R) (hL : L < R) (hr : 0 ≤ r) (hH : 0 ≤ H)
    (ν : Measure (Space × ℝ)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (hSupp : tsupport F ⊆ Metric.closedBall (0:Space) L ×ˢ (univ : Set ℝ))
    (hN : ∀ n, eLpNorm (iteratedFDeriv ℝ n F) p ν ≤ ENNReal.ofReal (H*weight n 0 r))
    (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m (fun z => conjugatingWeight a R z.1 • F z)) p ν ≤
      ENNReal.ofReal (6*H*weight m 0 (max (4/R) r)) := by
  let O := Metric.ball (0:Space) R ×ˢ (univ : Set ℝ)
  let P : Space × ℝ →L[ℝ] Space := fst ℝ Space ℝ
  let W := conjugatingWeight a R ∘ P
  let G (z : Space × ℝ) := W z • F z
  let B : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  have hO : IsOpen O := Metric.isOpen_ball.prod isOpen_univ
  have hFν : ∀ n, AEStronglyMeasurable
      (fun x => (1:ℝ) • iteratedFDerivWithin ℝ n F O x) (ν.restrict O) := by
    intro n
    have hC := (hF.continuous_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).aestronglyMeasurable (μ := ν.restrict O)
    apply hC.congr
    filter_upwards [ae_restrict_mem (μ := ν) hO.measurableSet] with x hx
    rw [one_smul,iteratedFDerivWithin_of_isOpen n hO hx]
  have hW : ContDiff ℝ ∞ W := (conjugatingWeight_contDiff a R).comp P.contDiff
  have hWb (n : ℕ) (z : Space × ℝ) (hz : z ∈ O) :
      ‖iteratedFDerivWithin ℝ n W O z‖ ≤ 2*weight n 0 (4/R) := by
    rw [iteratedFDerivWithin_of_isOpen n hO hz,
      P.iteratedFDeriv_comp_right (conjugatingWeight_contDiff a R) z (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
    let A := iteratedFDeriv ℝ n (conjugatingWeight a R) (P z)
    have hz' : ‖(P z)‖ ≤ R := by
      change ‖z.1‖ ≤ R
      exact (show ‖z.1‖ < R by simpa only [Metric.mem_ball,dist_zero_right] using hz.1).le
    refine (A.norm_compContinuousLinearMap_le (fun _ => P)).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg P)
      (norm_fst_le ℝ Space ℝ))).trans (conjugatingWeight_gevreyTwo_on_support ha hR _ hz' _)
  have hFbound (n : ℕ) :
      eLpNorm (fun x => (1:ℝ) • iteratedFDerivWithin ℝ n F O x) p (ν.restrict O) ≤
        ENNReal.ofReal (H*weight n 0 r) := by
    rw [eLpNorm_congr_ae (g := iteratedFDeriv ℝ n F) (by
      filter_upwards [ae_restrict_mem (μ := ν) hO.measurableSet] with x hx
      rw [one_smul,iteratedFDerivWithin_of_isOpen n hO hx])]
    exact (eLpNorm_restrict_le _ _ _ _).trans (hN n)
  have h := eLpNorm_iteratedFDerivWithin_bilinear_le_weight B hO.uniqueDiffOn
    hW.contDiffOn hF.contDiffOn (ν.restrict O) (ae_restrict_mem hO.measurableSet) hp
    (fun _ => 1) (A := 0) (R := 4/R) (S := r) (C := 2) (D := H) le_rfl
    (by positivity) hr (by norm_num) hH hWb hFν hFbound m
  have hSupp' : Function.support (iteratedFDeriv ℝ m G) ⊆ O :=
    (support_iteratedFDeriv_subset m).trans ((tsupport_smul_subset_right W F).trans
      (hSupp.trans (prod_mono (Metric.closedBall_subset_ball hL) Subset.rfl)))
  change eLpNorm (iteratedFDeriv ℝ m G) p ν ≤ _
  have hRestr : eLpNorm (iteratedFDeriv ℝ m G) p (ν.restrict O) = eLpNorm (iteratedFDeriv ℝ m G) p ν :=
    eLpNorm_restrict_eq_of_support_subset (μ := ν) (p := p) (s := O) (f := iteratedFDeriv ℝ m G) hSupp'
  have he : (fun x => (1:ℝ) • iteratedFDerivWithin ℝ m (fun y => B (W y) (F y)) O x) =ᵐ[ν.restrict O]
      iteratedFDeriv ℝ m G := by
    filter_upwards [ae_restrict_mem (μ := ν) hO.measurableSet] with x hx
    rw [one_smul, iteratedFDerivWithin_of_isOpen m hO hx]
    rfl
  have hWeight : 0 ≤ weight m 0 (max (4/R) r) := by unfold weight; positivity
  have hBudget : 3*‖B‖*2*H*weight m 0 (max (4/R) r) ≤ 6*H*weight m 0 (max (4/R) r) := by
    have hB : ‖B‖ ≤ 1 := opNorm_lsmul_le
    apply mul_le_mul_of_nonneg_right _ hWeight
    apply mul_le_mul_of_nonneg_right _ hH
    linarith only [hB]
  have hEq := eLpNorm_congr_ae (p := p) (μ := ν.restrict O) he
  exact hRestr.symm.le.trans (hEq.symm.le.trans (h.trans (ENNReal.ofReal_le_ofReal hBudget)))

end ChaplyginBlowup.Seed
