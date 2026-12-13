import ChaplyginBlowup.FirstChildPreviousGradientRate
import ChaplyginBlowup.FirstChildPreviousFrameOnActivation
import ChaplyginBlowup.FirstPacketNextParentOnActualWindow
import ChaplyginBlowup.OuterSeedExactHessianFromSelectedProfile

/-! The old gradient in the second-packet frame has a time derivative
budget from the same old exact seed and its physical pressure Hessian. -/

noncomputable section
open Set ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 12000000 in
theorem IsFirstPacketExactOuterChild.previous_gradient_budget_on_second_window
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0} {child : ExactOuterLayer μ z 1}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b N : ℕ} {hb : 6 ≤ b}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ Yquarter
      ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (hz : 1 ≤ z) (hℓ : 0 < ℓ) (target : ray.data.targetTime = outerSlowWidth z 0)
    (theta : ray.data.Θ ≤ 4*(z^4)^2) (gradient : FirstChildSlowGradientOnWindow ray child)
    {Tseed Bflow Cnext : ℝ} (hCh : 0 ≤ Ch)
    (seed : SolvesOn old.flow Tseed) (parentWindow : S/μ ≤ Tseed)
    (hessian : SeedMachEnthalpyHessianBound Tseed μ (z^4) Ch old.flow)
    (window : FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext) :
    let L := μ*child.target
    let I := Icc L (μ*child.nextPacketStop)
    let G := (96+(Ch+1))*outerShearSize z 0
    let B (τ : ℝ) := μ⁻¹ • fderiv ℝ (old.flow.v (τ/μ)) 0
    let B₁ (τ : ℝ) := -(slowPressureSpatialHessian μ old.flow (τ,0)+(B τ).comp (B τ))
    1 ≤ G ∧ ∀ τ ∈ I, HasDerivWithinAt B (B₁ τ) I τ ∧ ‖B τ‖ ≤ G ∧ ‖B₁ τ‖ ≤ G^2 := by
  intro L I G B B₁
  let A := outerShearSize z 0
  have oneA : 1 ≤ A := one_le_pow₀ (one_le_pow₀ hz)
  have hA := zero_le_one.trans oneA
  have oneG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (by linarith only [hCh]) oneA
  obtain ⟨_,_,_,_,_,_,_,frames⟩ :=
    cert.previous_frame_on_activation_window (zero_lt_one.trans_le hz) hℓ target theta gradient
  have hL : 0 < L := mul_pos hμ window.1
  have endTime : μ*child.nextPacketStop < S := by
    rw [mul_comm]
    exact (lt_div_iff₀ hμ).mp window.2.2.2.2.2.1
  refine ⟨oneG,?_⟩
  intro τ hτ
  have inside : τ ∈ Ioo (0:ℝ) S := ⟨hL.trans_le hτ.1,hτ.2.trans_lt endTime⟩
  have ⟨_,_,_,_,_,_,_,oldBound,_,_,_⟩ := frames τ ⟨hτ.1,inside.2.le⟩
  have rate := ray.center_gradient_riccati hμ seed parentWindow inside
  have oldpay : ‖B τ‖ ≤ G := oldBound.trans (mul_le_mul_of_nonneg_right (by linarith only [hCh]) hA)
  let t : Icc (0:ℝ) Tseed :=
    ⟨τ/μ,div_nonneg inside.1.le hμ.le,(div_le_div_of_nonneg_right inside.2.le hμ.le).trans parentWindow⟩
  have physical := (hessian t (0:Space)).1
  have Hcap : ‖slowPressureSpatialHessian μ old.flow (τ,0)‖ ≤ Ch*A := by
    rw [slowPressureSpatialHessian_eq_scaled,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg μ))]
    calc
      _ ≤ (μ^2)⁻¹*(Ch*μ^2*(z^4)^1000) := mul_le_mul_of_nonneg_left physical (inv_nonneg.mpr (sq_nonneg μ))
      _ = _ := by change _ = Ch*(z^4)^1000; field_simp [hμ.ne']
  have comp : ‖(B τ).comp (B τ)‖ ≤ (96*A)^2 := (opNorm_comp_le _ _).trans
    (by simpa only [pow_two] using mul_le_mul oldBound oldBound (norm_nonneg _) (by positivity))
  refine ⟨rate.hasDerivWithinAt,oldpay,?_⟩
  change ‖-(slowPressureSpatialHessian μ old.flow (τ,0)+(B τ).comp (B τ))‖ ≤ _
  rw [norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add Hcap comp).trans ?_)
  let D := (Ch+1)*A
  have d : 0 ≤ D := by dsimp only [D]; positivity
  have oneD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith only [hCh]) oneA
  have mag : Ch*A ≤ D^2 := calc
    _ ≤ D := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hA
    _ ≤ D^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right d oneD
  change Ch*A+(96*A)^2 ≤ ((96+(Ch+1))*A)^2
  rw [add_mul]
  nlinarith only [mag,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 96) hA) d]

end ChaplyginBlowup.Seed
