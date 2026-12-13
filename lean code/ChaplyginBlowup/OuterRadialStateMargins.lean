import ChaplyginBlowup.OuterSeedExactRadialFromSelectedProfile
import ChaplyginBlowup.AcousticDensityEnvelope
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Uniform physical state margins from the radial L¹ gradient budget,
reflection of velocity and the far-field state of the actual Newton solution. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Helmholtz

private theorem norm_sub_origin_le_radial {f : Space → Space} {B : ℝ → ℝ}
    (smooth : ContDiff ℝ 1 f) (integrable : IntegrableOn B (Ioi 0)) (nonneg : ∀ r, 0 ≤ B r)
    (gradient : ∀ x, ‖fderiv ℝ f x‖ ≤ B ‖x‖) (x : Space) : ‖f x-f 0‖ ≤ ∫ r in Ioi (0:ℝ), B r := by
  by_cases zero : ‖f x-f 0‖ = 0
  · rw [zero]; exact integral_nonneg nonneg
  obtain ⟨l,one,normEq⟩ := exists_dual_vector ℝ (f x-f 0) zero
  have derivative (y : Space) : ‖fderiv ℝ (fun y => l (f y)) y‖ ≤ B ‖y‖ := by
    have d := (l.hasFDerivAt.comp y (smooth.differentiable one_ne_zero y).hasFDerivAt).fderiv
    change ‖fderiv ℝ (l ∘ f) y‖ ≤ _
    rw [d]
    exact (l.opNorm_comp_le _).trans (by simpa only [one,one_mul] using gradient y)
  have h := sound_oscillation_le_radial_integral (l.contDiff.comp smooth) integrable nonneg derivative x
  change l (f x-f 0) = ‖f x-f 0‖ at normEq
  change |l (f x)-l (f 0)| ≤ _ at h
  rw [← map_sub,normEq] at h
  exact (le_abs_self _).trans h

theorem ClosedSeedNewtonSolution.strict_state_of_radial_budget
    {S T aw R err δ : ℝ} {q : ℕ} {Z : SpaceTime → SoundState}
    (sol : ClosedSeedNewtonSolution Z S aw R err q) (hTS : T ≤ S)
    (hδ : 0 ≤ δ) (small : δ ≤ 1/8) (radial : SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) sol.flow) :
    ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
      let c := (sol.flow.ρ w.1 w.2)⁻¹
      (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
        ‖sol.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c := by
  obtain ⟨B,_,_,pos,integ,budget,grad⟩ := radial
  have hIntegral : (∫ r in Ioi (0:ℝ), B r) ≤ δ := by
    have h := (le_self_add : eLpNorm B 1 _ ≤ _).trans budget
    have eq : (∫ r in Ioi (0:ℝ), B r) = (eLpNorm B 1 (volume.restrict (Ioi (0:ℝ)))).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall pos) integ.1,eLpNorm_one_eq_lintegral_enorm]
      exact congrArg ENNReal.toReal (lintegral_congr fun r => (Real.enorm_of_nonneg (pos r)).symm)
    exact eq.trans_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hδ))
  intro w hw
  let t : Icc (0:ℝ) T := ⟨w.1,hw.1⟩
  let s : Icc (0:ℝ) S := ⟨w.1,hw.1.1,hw.1.2.trans hTS⟩
  let v := sol.flow.v w.1
  let c (x : Space) := (sol.flow.ρ w.1 x)⁻¹
  have smooth : ContDiff ℝ ∞ (fun x : Space => (v x,c x)) :=
    sol.closedSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨s.property,mem_univ x⟩)
  have odd := (sol.reflection s 0).2
  rw [neg_zero] at odd
  have zero : v 0 = 0 := by
    have twice : v 0 + v 0 = 0 := eq_neg_iff_add_eq_zero.mp odd
    have two : (2:ℝ) • v 0 = 0 := by simpa only [two_smul] using twice
    exact (smul_eq_zero.mp two).resolve_left (by norm_num)
  have vel := norm_sub_origin_le_radial (smooth.fst.of_le (by simp)) integ pos
    (fun x => (le_add_of_nonneg_right (norm_nonneg _)).trans (grad t x)) w.2
  rw [zero,sub_zero] at vel
  have osc (x : Space) : |c x-c 0| ≤ δ :=
    (sound_oscillation_le_radial_integral (smooth.snd.of_le (by simp)) integ pos
      (fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans (grad t x)) x).trans hIntegral
  have cMem : MemLp (fun x => c x-1) 2 volume := (sol.spatialSobolev s []).2
  have center : |1-c 0| ≤ δ := by
    by_contra! h
    let d := |1-c 0|-δ
    have hd : 0 < d := sub_pos.mpr h
    have lower (x : Space) : d ≤ ‖c x-1‖ := by
      have tri := abs_sub_le (1:ℝ) (c x) (c 0)
      rw [abs_sub_comm (1:ℝ) (c x)] at tri
      dsimp only [d]
      rw [Real.norm_eq_abs]
      linarith only [tri,osc x]
    have constant : MemLp (fun _ : Space => d) 2 volume :=
      cMem.norm.mono' aestronglyMeasurable_const (Eventually.of_forall fun x => by
        simpa only [Real.norm_of_nonneg hd.le] using lower x)
    have finite := ((memLp_const_iff (by norm_num) (by norm_num)).mp constant).resolve_left hd.ne'
    simp at finite
  have triangle := abs_sub_le (c w.2) (c 0) 1
  rw [abs_sub_comm (c 0) 1] at triangle
  have bounds := abs_le.mp (triangle.trans ((add_le_add (osc w.2) center).trans_eq (two_mul δ).symm))
  change 1/2+2*(1/64) ≤ c w.2 ∧ c w.2 ≤ 2-2*(1/64) ∧ ‖v w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c w.2
  obtain ⟨lo,hi⟩ := bounds
  have vsmall := vel.trans hIntegral
  constructor
  · linarith
  constructor <;> linarith

end ChaplyginBlowup.Seed
