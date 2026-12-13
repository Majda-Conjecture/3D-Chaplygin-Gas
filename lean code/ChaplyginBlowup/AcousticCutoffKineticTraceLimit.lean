import ChaplyginBlowup.AcousticCutoffTraceUniqueness
import ChaplyginBlowup.SobolevCutoffLimit

/-! Remove the dyadic cutoff at any observation of the original
continuous kinetic trace, with the actual Hardy control. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 3500000 in
/-- The true cutoff pressure and product gradient converge in the same
original spatial L² fields at a fixed closed time. -/
theorem dyadicCutoff_kinetic_representatives_tendsto
    (P : ScalarL2) (Ψ : Potential) (Q : SpatialL2)
    (hHom : (Ψ,Q) ∈ homogeneousSpace (volume : Measure Space))
    (P' : ℕ → ScalarL2) (Q' : ℕ → SpatialL2) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let R (n : ℕ) := (2:ℝ)^(m n)
    let χ (n : ℕ) := outerCutoff (R n)
    (∀ n, (P' n : Space → ℝ) =ᵐ[volume] fun x => χ n x*P x) →
    (∀ n, (Q' n : Space → Space) =ᵐ[volume] fun x => χ n x • Q x+Ψ x • gradient (χ n) x) →
    Tendsto P' atTop (𝓝 P) ∧ Tendsto Q' atTop (𝓝 Q) := by
  intro R χ hP hQ
  let U : Variables Unit := ⟨fun z => P z.2,fun z => Q z.2,fun z => Ψ z.2⟩
  obtain ⟨K,hK,hCut⟩ := Variables.cutError_bound
  let B (x : Space) := ‖P x‖+‖Q x‖+‖Ψ x/‖x‖‖
  have hHardy : MemLp (fun x : Space => Ψ x/‖x‖) 2 volume :=
    ⟨((Lp.aestronglyMeasurable Ψ).aemeasurable.div continuous_norm.aemeasurable).aestronglyMeasurable,
      (Hardy.homogeneous_hardy hHom).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)⟩
  have hB : MemLp B 2 volume := (((Lp.memLp P).norm.add (Lp.memLp Q).norm).add hHardy.norm)
  let D (x : Space) := K*B x
  have hD : MemLp D 2 volume := hB.const_mul K
  have hSize (x : Space) : U.size ((),x) ≤ B x := by
    change Real.sqrt ((P x)^2+‖Q x‖^2+(Ψ x/‖x‖)^2) ≤ B x
    have ha : 0 ≤ ‖P x‖ := norm_nonneg _
    have hb : 0 ≤ ‖Q x‖ := norm_nonneg _
    have hc : 0 ≤ ‖Ψ x/‖x‖‖ := norm_nonneg _
    have h₁ : ‖P x‖^2 = (P x)^2 := by rw [Real.norm_eq_abs,sq_abs]
    have h₂ : ‖Ψ x/‖x‖‖^2 = (Ψ x/‖x‖)^2 := by rw [Real.norm_eq_abs,sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by dsimp [B]; positivity,?_⟩
    dsimp only [B]
    nlinarith only [h₁,h₂,mul_nonneg ha hb,mul_nonneg hb hc,mul_nonneg ha hc]
  have hR : Tendsto R atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp hm
  have hPoint (x : Space) : ∀ᶠ n : ℕ in atTop, ‖x‖ < R n := hR.eventually_gt_atTop ‖x‖
  have hCut₁ (n : ℕ) (x : Space) :
      |χ n x*P x-P x|+‖χ n x • Q x+Ψ x • gradient (χ n) x-Q x‖ ≤ ‖D x‖ := by
    have h := hCut U (R n) (by dsimp [R]; positivity) ((),x)
    have h₀ : 0 ≤ U.cutError (R n) ((),x) := add_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg h₀] at h
    rw [Real.norm_of_nonneg (show 0 ≤ D x from mul_nonneg hK.le (by dsimp [B]; positivity))]
    exact h.trans (mul_le_mul_of_nonneg_left (hSize x) hK.le)
  constructor
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' P' P).mpr
    apply l2_vanish_dominated (fun n => (Lp.aestronglyMeasurable (P' n)).sub (Lp.aestronglyMeasurable P)) hD.2.ne
    · intro n
      filter_upwards [hP n] with x hx
      change ‖P' n x-P x‖ ≤ ‖D x‖
      rw [hx,Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hCut₁ n x)
    · filter_upwards [ae_all_iff.mpr hP] with x hx
      filter_upwards [hPoint x] with n hn
      change P' n x-P x = 0
      have hχ : χ n x = 1 :=
        outerCutoff_inner (show 0 < R n by dsimp [R]; positivity) hn.le
      rw [hx n,hχ,one_mul,sub_self]
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' Q' Q).mpr
    apply l2_vanish_dominated (fun n => (Lp.aestronglyMeasurable (Q' n)).sub (Lp.aestronglyMeasurable Q)) hD.2.ne
    · intro n
      filter_upwards [hQ n] with x hx
      change ‖Q' n x-Q x‖ ≤ ‖D x‖
      rw [hx]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hCut₁ n x)
    · filter_upwards [ae_all_iff.mpr hQ] with x hx
      filter_upwards [hPoint x] with n hn
      have hr : 0 < R n := by dsimp [R]; positivity
      have hGrad : gradient (χ n) x = 0 := (outerCutoff_flat hr x (Or.inl hn)).1
      have hχ : χ n x = 1 := outerCutoff_inner hr hn.le
      change Q' n x-Q x = 0
      rw [hx n,hχ,hGrad,one_smul,smul_zero,add_zero,sub_self]

end ChaplyginBlowup.Acoustic
