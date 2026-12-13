import ChaplyginBlowup.ProfileAngularPrimitive
import ChaplyginBlowup.OpenAIGeometry.CompactParameterIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smoothness of the actual angular mean and normalized primitive.
Adapted from OpenAI, NavierStokesAndEuler, Euler/AnglePrimitiveSpatialRegularity.lean,
revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. -/

noncomputable section

open Set Filter MeasureTheory Metric EulerCompactParameterIntegral
open scoped ContDiff Topology

namespace ChaplyginBlowup.Angle

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem averageOf_joint_contDiff {P : ℝ} (hP : 0 ≤ P) {F : X × ℝ → E}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun x => averageOf P (fun θ => F (x,θ))) :=
  (integral_contDiff 0 P hP F hF).const_smul _

theorem rawPrimitive_joint_contDiff {F : X × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : X × ℝ => ∫ s in (0 : ℝ)..z.2, F (z.1,s)) := by
  have hG : ContDiff ℝ ∞ (fun z : (X × ℝ) × ℝ => F (z.1.1,z.1.2*z.2)) :=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hi := integral_contDiff 0 1 zero_le_one _ hG
  have he (z : X × ℝ) : (z.2 • ∫ s in (0 : ℝ)..1, F (z.1,z.2*s)) =
      ∫ s in (0 : ℝ)..z.2, F (z.1,s) := by
    simpa only [mul_zero,mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun s => F (z.1,s)) z.2
  simpa only [Pi.smul_def',he] using contDiff_snd.smul hi

theorem normalizedPrimitive_joint_contDiff {P : ℝ} (hP : 0 ≤ P) {F : X × ℝ → E}
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : X × ℝ => normalizedPrimitive P (fun θ => F (z.1,θ)) z.2) := by
  have hr := rawPrimitive_joint_contDiff hF
  have hm := averageOf_joint_contDiff hP hr
  exact hr.sub (hm.comp contDiff_fst)

set_option maxHeartbeats 7800000 in
/-- The normalization is local in the base point, and it preserves joint
smoothness on an open base region with the full angular variable. -/
theorem normalizedPrimitive_joint_contDiffOn [FiniteDimensional ℝ X]
    {O : Set X} (hO : IsOpen O) {P : ℝ} (hP : 0 ≤ P) {F : X × ℝ → E}
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun z : X × ℝ => normalizedPrimitive P (fun θ => F (z.1,θ)) z.2)
      (O ×ˢ (univ : Set ℝ)) := by
  intro z hz
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hz.1)
  let B : ContDiffBump z.1 := ⟨ε/4,ε/2,by positivity,by linarith⟩
  have hB : tsupport (B : X → ℝ) ⊆ O := by
    rw [B.tsupport_eq]
    apply Subset.trans _ hBall
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hε))
  let G (y : X × ℝ) := B y.1 • F y
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y.1 ∈ O
    · exact (B.contDiff.comp contDiff_fst).contDiffAt.smul
        (hF.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩))
    · have hNot : y.1 ∉ tsupport (B : X → ℝ) := fun hw => hy (hB hw)
      have hb0 := (notMem_tsupport_iff_eventuallyEq.mp hNot).comp_tendsto continuous_fst.continuousAt
      apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [hb0] with w hw
      change B w.1 • F w = 0
      rw [show B w.1 = 0 from hw,zero_smul]
  have hEq : (fun y : X × ℝ => normalizedPrimitive P (fun θ => F (y.1,θ)) y.2) =ᶠ[𝓝 z]
      fun y => normalizedPrimitive P (fun θ => G (y.1,θ)) y.2 := by
    have hNear : ∀ᶠ y : X × ℝ in 𝓝 z, y.1 ∈ ball z.1 (ε/4) :=
      continuous_fst.continuousAt.eventually (ball_mem_nhds _ (div_pos hε (by norm_num)))
    filter_upwards [hNear] with y hy
    have hg : (fun θ => G (y.1,θ)) = fun θ => F (y.1,θ) := by
      funext θ
      change B y.1 • F (y.1,θ) = F (y.1,θ)
      rw [B.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]
    rw [hg]
  exact ((normalizedPrimitive_joint_contDiff hP hG).contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt

end ChaplyginBlowup.Angle
