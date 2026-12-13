import ChaplyginBlowup.SeedCorrectedPhysicalFirstDerivatives
import ChaplyginBlowup.PhysicalGradientFrobenius
import ChaplyginBlowup.FirstPacketNewtonHessianAccuracy

/-! Transfer the finite spatial gradient to its exact Newton solution
through the spatial jet on each closed time slice. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem ClosedSeedNewtonSolution.slow_velocity_gradient_from_finite_packet
    {T R μ freq Y Dq : ℝ} {q N : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R (freq^(-(N:ℝ)+Dq)) q)
    (hq : 1 ≤ q) (order : Dq+(q:ℝ)+20 ≤ N)
    (smooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (hμ : 0 < μ) (hY : 4 ≤ Y) (scale : Y^4 = freq) (mach : μ⁻¹ ≤ Y)
    (v : SpaceTime → Space) (t : Icc (0:ℝ) T) (x : Space) (fast : Space →L[ℝ] Space)
    (finite : ‖velocityJacobian (Prod.fst ∘ Z) (t,x)-velocityJacobian v (t,x)-fast‖ ≤ Y/freq) :
    let J := velocityJacobian (Function.uncurry correction.flow.v) (t,x)
    let B := velocityJacobian v (t,x)
    let E := μ⁻¹ • (J-B-fast)
    ‖E‖ ≤ freq^(-(1/4):ℝ) ∧ spatialMatrixFrobeniusNorm E ≤ freq^(-(1/4):ℝ) ∧
      μ⁻¹ • J = μ⁻¹ • B+μ⁻¹ • fast+E := by
  intro J B E
  let Ja := velocityJacobian (Prod.fst ∘ Z) (t,x)
  let err := freq^(-(N:ℝ)+Dq)
  have hY₁ := (by norm_num : (1:ℝ) ≤ 4).trans hY
  have hYp := zero_lt_one.trans_le hY₁
  have hf : 1 ≤ freq := (one_le_pow₀ hY₁).trans_eq scale
  have hfp := zero_lt_one.trans_le hf
  obtain ⟨nonneg,_,paid⟩ := packet_newton_hessian_accuracy_of_retained_order
    ((by norm_num : (2:ℝ) ≤ 4).trans hY) scale order
  have accuracy : 3*err ≤ Y/freq := calc
    _ ≤ 6*err := by linarith only [nonneg]
    _ ≤ Y/freq^2 := paid
    _ ≤ Y/freq := div_le_div_of_nonneg_left hYp.le hfp (by simpa only [pow_two] using le_mul_of_one_le_right hfp.le hf)
  have weight : 1 ≤ conjugatingWeight (5/4) R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have actual := ((correction.first_physical_jet_errors hq smooth).1 t x).1
  have difference : ‖J-Ja‖ ≤ Y/freq := (le_mul_of_one_le_left (norm_nonneg _) weight).trans (actual.trans accuracy)
  have total : ‖J-B-fast‖ ≤ Y/freq+Y/freq := calc
    _ = ‖(J-Ja)+(Ja-B-fast)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add difference finite)
  have scaled : 2*‖E‖ ≤ Y⁻¹ := calc
    _ = 2*(μ⁻¹*‖J-B-fast‖) := by simp only [E,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    _ ≤ 2*(Y*(Y/freq+Y/freq)) := mul_le_mul_of_nonneg_left
      (mul_le_mul mach total (norm_nonneg _) hYp.le) zero_le_two
    _ = (4/Y)*Y⁻¹ := by
      rw [← scale]
      field_simp [hYp.ne']
      ring
    _ ≤ _ := mul_le_of_le_one_left (inv_nonneg.mpr hYp.le) ((div_le_one hYp).mpr hY)
  have quarter : freq^(-(1/4):ℝ) = Y⁻¹ := by
    rw [← scale,Real.rpow_neg (pow_nonneg hYp.le _),← Real.rpow_natCast,← Real.rpow_mul hYp.le]
    norm_num
  rw [quarter]
  refine ⟨by linarith only [scaled,norm_nonneg E],(spatialMatrixFrobeniusNorm_le_two_opNorm E).trans scaled,?_⟩
  dsimp only [E]
  rw [smul_sub,smul_sub]
  abel

end ChaplyginBlowup.Seed
