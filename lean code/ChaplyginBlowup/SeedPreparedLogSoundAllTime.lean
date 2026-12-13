import ChaplyginBlowup.SeedPreparedSoundAllTime
import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.SeedUniformClosedTimeSup

/-! The derivative of log c in the amplitude divergence, at every
required physical time order. The initial time order uses the acoustic
equation for the Mach-square bound on the spatial pressure gradient. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.log_sound_gradient_time_grades (n : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
      ContDiffOn ℝ ∞ (seedLogSoundGradient c) S ∧ ∀ (t : Icc (0:ℝ) T) j, j ≤ n →
        SpatialGevreySup (fun x => orderedDerivativeWithin S (List.replicate j ((1,0):SpaceTime))
          (seedLogSoundGradient c) (t,x)) (H*μ^2) D := by
  obtain ⟨C,D,hC,hD,grades⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let L := lsmul ℝ ℝ (E := Space →L[ℝ] ℝ)
  let B₀ := ‖L‖*C*C
  let B₁ := 12*D*C
  let H := B₀+B₁
  let A₀ := (2:ℝ)^n*(‖L‖*C*H)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hh : 0 ≤ H := add_nonneg hB₀ hB₁
  have ha : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  refine ⟨1+A₀,2*(4*D),by positivity,by positivity,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K hist T S c
  obtain ⟨range,si,bounds⟩ := grades hτ hμ hu hist
  have smooth := hist
  obtain ⟨_,_,_,_,_,_,physical,_⟩ := smooth
  have sc : ContDiffOn ℝ ∞ c S := physical.snd
  have nz (z : SpaceTime) (hz : z ∈ S) : c z ≠ 0 := ((by norm_num : (0:ℝ) < 2⁻¹).trans_le (range z hz).1).ne'
  have hT : 0 < T := div_pos hτ hμ
  let J (z : SpaceTime) := fderiv ℝ (fun x => c (z.1,x)) z.2
  let q := seedLogSoundGradient c
  let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
  have sq : ContDiffOn ℝ ∞ q S := (seedLogSoundGradient_time_rate hT sc nz).1
  have sJ : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet hT c sc).1
  refine ⟨sq,?_⟩
  intro t j jn
  obtain ⟨initial,g⟩ := bounds t
  have cReg : ContDiff ℝ ∞ (fun x : Space => c (t,x)) := contDiffOn_univ.mp
    (sc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have qReg : ContDiff ℝ ∞ (fun x : Space => q (t,x)) := contDiffOn_univ.mp
    (sq.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have jBounds (i : ℕ) (hi : i ≤ n) : SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) J (t,x))
      (H*μ^2) (4*D) := by
    by_cases zero : i = 0
    · subst i
      have c₀ : SpatialGevreySup (fun x => c (t,x)) C D := by
        simpa only [List.replicate_zero,orderedDerivativeWithin,if_true,pow_zero,mul_one] using (g 0 (Nat.zero_le _)).1
      have fromQ := SpatialGevreySup.bilinear L cReg qReg hC.le (mul_nonneg hC.le (sq_nonneg μ)) hD.le c₀ initial
      have rep : (fun x : Space => J (t,x)) = fun x => L (c (t,x)) (q (t,x)) := by
        funext x
        change J (t,x) = c (t,x) • ((c (t,x))⁻¹ • J (t,x))
        rw [smul_smul,mul_inv_cancel₀ (nz _ ⟨t.property,mem_univ x⟩),one_smul]
      change SpatialGevreySup (fun x => J (t,x)) (H*μ^2) (4*D)
      rw [rep]
      exact spatialGevreySup_mono (by positivity) (by positivity)
        ((by dsimp only [B₀]; ring : ‖L‖*C*(C*μ^2) = B₀*μ^2).le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₁) (sq_nonneg μ)))
        (by linarith) fromQ
    · have rate := (g i hi).1
      simp only [if_neg zero,pow_one] at rate
      have jac := spatialJacobian_time_sup_grade hT (mul_nonneg hC.le (sq_nonneg μ)) hD.le i t c sc rate
      exact spatialGevreySup_mono (by positivity) (by positivity)
        ((by dsimp only [B₁]; ring : 12*D*(C*μ^2) = B₁*μ^2).le.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀) (sq_nonneg μ))) le_rfl jac
  have zeroOrder : μ^2 ≤ 1 := pow_le_one₀ hμ.le hu
  have prod := bilinear_time_uniform_sup L hT (show 0 ≤ 4*D by positivity) hC.le (mul_nonneg hh (sq_nonneg μ))
    j t (fun z => (c z)⁻¹) J si sJ (fun i hi => by
      have ci := (g i (hi.trans jn)).2
      have small : (μ^2)^(if i = 0 then 0 else 1 : ℕ) ≤ 1 := pow_le_one₀ (sq_nonneg μ) zeroOrder
      exact spatialGevreySup_mono (by positivity) hD.le
        ((mul_le_mul_of_nonneg_left small hC.le).trans_eq (mul_one C)) (by linarith) ci)
    (fun i hi => jBounds i (hi.trans jn))
  have cst := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) jn)
    (show 0 ≤ ‖L‖*C*(H*μ^2) by positivity)
  apply spatialGevreySup_mono (by positivity) (by positivity) _ le_rfl prod
  exact (cst.trans_eq (by dsimp only [A₀]; ring : (2:ℝ)^n*(‖L‖*C*(H*μ^2)) = A₀*μ^2)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg μ))

end ChaplyginBlowup.Seed
