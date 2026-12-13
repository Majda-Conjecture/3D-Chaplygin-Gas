import ChaplyginBlowup.RayTargetCompressionOnActivationClock
import ChaplyginBlowup.FirstPacketExactOuterChildOnRay

/-! The previous physical center frame gives a quantitative negative
compression in the direction used for the next activation. -/

noncomputable section
open Set InnerProductSpace EulerPacketMovingFrame
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

theorem IsFirstPacketExactOuterChild.activation_compression
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
      ε X Ch εsolver Csolver Bphys γ Cq Dq child) :
    ⟪child.normal,child.parentGradient child.normal⟫_ℝ ≤ -(40*(μ*child.target))⁻¹ := by
  let D := ray.data
  have target : D.targetTime ∈ Icc (0:ℝ) S := by simpa only [ray.window] using ray.data.target_time_mem
  have time : child.target = D.targetTime/μ := cert.1
  let t : Icc (0:ℝ) (S/μ) := ⟨child.target,by rw [time]; exact div_nonneg target.1 hμ.le,
    by rw [time]; exact div_le_div_of_nonneg_right target.2 hμ.le⟩
  have clock : μ*child.target = D.targetTime := by rw [time]; field_simp [hμ.ne']
  have fast : μ*(t:ℝ) = D.targetTime := clock
  have actual := ray.gradient t D.center
  rw [ray.center,ray.center_fixed t,fast] at actual
  have base : child.parentGradient = D.M D.center D.targetTime := calc
    _ = μ⁻¹ • fderiv ℝ (old.flow.v child.target) 0 := cert.2.2.1
    _ = μ⁻¹ • (μ • D.M D.center D.targetTime) := congrArg (fun A : Space →L[ℝ] Space => μ⁻¹ • A) actual
    _ = _ := by rw [smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
  obtain ⟨F,F₁,Z,Z₁,geometry⟩ := ray.geometry
  have compression := Ray.PhysicalGeometryConclusion.target_compression_on_activation_clock geometry
  have activation : ray.data.targetTime-ray.data.t₀ = μ*child.target := by rw [ray.start,sub_zero,clock]
  rw [activation] at compression
  rw [base,cert.2.2.2.2.1]
  exact compression

end ChaplyginBlowup.Seed
