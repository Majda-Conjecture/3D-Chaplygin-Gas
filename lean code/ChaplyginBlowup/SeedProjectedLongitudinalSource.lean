import ChaplyginBlowup.ProjectedSoundProfiles

/-! Projection of the actual incoming longitudinal profile. Its velocity is
parallel to the phase normal on the physical open cylinder. Extract the
coefficient from the profile itself so its material derivative drops out. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed
open Acoustic

theorem projectedLongitudinalSource_of_parallel_slice {O : Set SpaceTime}
    (hO : IsOpen O) {z : SpaceTime} (hz : z ∈ O) {θ : ℝ}
    {v m : SpaceTime → Space} {c : SpaceTime → ℝ} {P : SoundProfile}
    (hv : DifferentiableAt ℝ v z) (hc : DifferentiableAt ℝ c z)
    (hm : DifferentiableAt ℝ m z) (hm₀ : ∀ y ∈ O, m y ≠ 0)
    (hP : DifferentiableAt ℝ P (z,θ))
    (hPar : ∀ y ∈ O, ∃ a : ℝ, (P (y,θ)).fst = a • m y)
    (hMove : materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) :
    let l (y : SpaceTime) := ⟪m y,(P (y,θ)).fst⟫_ℝ/‖m y‖^2
    phaseTransverse (m z) (profileLinearized (fun y => (v y,c y)) P (z,θ)).fst =
      phaseTransverse (m z) (l z • (velocityJacobian v z-(velocityJacobian v z).adjoint) (m z)-
        spatialGradient (fun y => c y*(P (y,θ)).snd) z) := by
  intro l
  let w (y : SpaceTime) := (P (y,θ)).fst
  have hSlice : DifferentiableAt ℝ w z :=
    (hP.comp z (hasFDerivAt_prodMk_left z θ).differentiableAt).fst
  have hEq : w =ᶠ[𝓝 z] (fun y => l y • m y) := by
    filter_upwards [hO.mem_nhds hz] with y hy
    obtain ⟨a,ha⟩ := hPar y hy
    have hd : ‖m y‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hm₀ y hy))
    simp only [w,l,ha,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [mul_div_cancel_right₀ _ hd]
  have hNum : DifferentiableAt ℝ (fun y => ⟪m y,w y⟫_ℝ) z := hm.inner ℝ hSlice
  have hDen : DifferentiableAt ℝ (fun y => ‖m y‖^2) z := hm.norm_sq (𝕜 := ℝ)
  have hNon : ‖m z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hm₀ z hz))
  have hl : DifferentiableAt ℝ l z := by
    have he : l = (fun y : SpaceTime => ⟪m y,w y⟫_ℝ) * (fun y : SpaceTime => ‖m y‖^2)⁻¹ :=
      funext fun y => div_eq_mul_inv _ _
    rw [he]
    exact hNum.mul (hDen.inv hNon)
  rw [profileLinearized_eq_slice hv hc hP]
  calc
    _ = phaseTransverse (m z)
          (soundLinearization v c (fun y => l y • m y) (fun y => (P (y,θ)).snd) z).fst := by
      change phaseTransverse (m z) (fderiv ℝ w z (1,v z)+velocityJacobian v z (w z)-_) = _
      rw [hEq.fderiv_eq (𝕜 := ℝ),hEq.eq_of_nhds]
      rfl
    _ = _ := phaseTransverse_longitudinal_profile (hm₀ z hz) hm hl hMove

end ChaplyginBlowup.Seed
