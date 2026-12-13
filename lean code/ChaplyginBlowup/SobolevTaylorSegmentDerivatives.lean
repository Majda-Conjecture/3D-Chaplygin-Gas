import ChaplyginBlowup.IteratedCompactParameterIntegral
import ChaplyginBlowup.SobolevTaylorTelescoping
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Derivative bounds for Taylor's actual segment-average coefficient.
The two consecutive smoothed profiles give the same dyadic scale on the
whole segment. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Sobolev

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem taylorSegmentAverage_smooth_and_iteratedFDeriv_le
    (G : E → F) (hG : ContDiff ℝ ∞ G) (u v : X → E)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (n : ℕ) (x : X)
    {C D : ℝ}
    (outer : ∀ t ∈ Icc (0:ℝ) 1, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (fderiv ℝ G) (u x+t • (v x-u x))‖ ≤ C)
    (inner : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i u x‖ ≤ D^i ∧ ‖iteratedFDeriv ℝ i v x‖ ≤ D^i) :
    ContDiff ℝ ∞ (fun y => taylorSegmentAverage G (u y) (v y-u y)) ∧
    ‖iteratedFDeriv ℝ n (fun y => taylorSegmentAverage G (u y) (v y-u y)) x‖ ≤ (n.factorial:ℝ)*C*D^n := by
  let S (z : X × ℝ) := u z.1+z.2 • (v z.1-u z.1)
  let A := (fderiv ℝ G) ∘ S
  have smoothDG := (contDiff_infty_iff_fderiv.mp hG).2
  have smoothS : ContDiff ℝ ∞ S := (hu.comp contDiff_fst).add
    (contDiff_snd.smul ((hv.sub hu).comp contDiff_fst))
  have smoothA : ContDiff ℝ ∞ A := smoothDG.comp smoothS
  refine ⟨EulerCompactParameterIntegral.integral_contDiff 0 1 zero_le_one A smoothA,?_⟩
  change ‖iteratedFDeriv ℝ n (fun y => ∫ t in (0:ℝ)..1, A (y,t)) x‖ ≤ _
  rw [(EulerCompactParameterIntegral.iteratedFDeriv_intervalIntegral_eq_and_joint_smooth n
    (a := 0) (b := 1) zero_le_one A smoothA).2]
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ n (fun y => A (y,t)) x‖ ≤ (n.factorial:ℝ)*C*D^n := by
    let w (y : X) := S (y,t)
    have smoothW : ContDiff ℝ ∞ w := hu.add ((hv.sub hu).const_smul t)
    change ‖iteratedFDeriv ℝ n ((fderiv ℝ G) ∘ w) x‖ ≤ _
    have hn : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
    refine norm_iteratedFDeriv_comp_le smoothDG smoothW hn x (outer t ht) ?_
    intro i hi hin
    obtain ⟨hU,hV⟩ := inner i hi hin
    have eq : w = (1-t) • u+t • v := by
      funext y
      change u y+t • (v y-u y) = (1-t) • u y+t • v y
      rw [smul_sub,sub_smul,one_smul]
      abel
    have h_i : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl i
    have dU : ContDiff ℝ i u := hu.of_le h_i
    have dV : ContDiff ℝ i v := hv.of_le h_i
    rw [eq]
    change ‖iteratedFDeriv ℝ i ((fun y => (1-t) • u y)+(fun y => t • v y)) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (dU.const_smul (1-t)).contDiffAt (dV.const_smul t).contDiffAt,
      iteratedFDeriv_const_smul_apply' dU.contDiffAt,iteratedFDeriv_const_smul_apply' dV.contDiffAt]
    calc
      _ ≤ ‖(1-t) • iteratedFDeriv ℝ i u x‖+‖t • iteratedFDeriv ℝ i v x‖ := norm_add_le _ _
      _ ≤ (1-t)*D^i+t*D^i := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hV ht.1)
      _ = _ := by ring
  have aeBound : ∀ᵐ t : ℝ, t ∈ Ioc 0 1 →
      ‖iteratedFDeriv ℝ n (fun y => A (y,t)) x‖ ≤ (n.factorial:ℝ)*C*D^n :=
    Filter.Eventually.of_forall fun t ht => bound t (Ioc_subset_Icc_self ht)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using
    (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ) ≤ 1)
      aeBound (intervalIntegrable_const (c := (n.factorial:ℝ)*C*D^n)))

end ChaplyginBlowup.Sobolev
