import ChaplyginBlowup.SoundProfileHessian

/-! Identify the spatial Hessian of the sound-speed form of the
enthalpy with the curvature operator used in the physical inverse. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem velocityJacobian_spatialGradient_enthalpy_inv_sound_of_differentiable
    {c : SpaceTime → ℝ} (t : ℝ) (x : Space)
    (hc : ∀ y : Space, DifferentiableAt ℝ c (t,y)) :
    velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (c z)⁻¹))) (t,x) =
      fderiv ℝ (gradient (fun y : Space => (1-(c (t,y))^2)/2)) x := by
  let u := chaplyginEnthalpy (fun z => (c z)⁻¹)
  have hForm : u = fun z => (1-(c z)^2)/2 := by
    funext z
    simp only [u,chaplyginEnthalpy,inv_inv]
  have hSlice : (fun y : Space => spatialGradient u (t,y)) = gradient (fun y : Space => u (t,y)) := by
    funext y
    apply spatialGradient_slice
    rw [hForm]
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const (1:ℝ)).sub ((hc y).pow 2)).mul (differentiableAt_const ((2:ℝ)⁻¹))
  change fderiv ℝ (fun y : Space => spatialGradient u (t,y)) x = _
  rw [hSlice,hForm]

theorem velocityJacobian_spatialGradient_enthalpy_inv_sound_on_closedSlab {T : ℝ}
    {c : SpaceTime → ℝ} (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (c z)⁻¹))) (t,x) =
      fderiv ℝ (gradient (fun y : Space => (1-(c (t,y))^2)/2)) x := by
  have hInt := hc.mono (show Ioo 0 T ×ˢ (univ : Set Space) ⊆ Icc 0 T ×ˢ (univ : Set Space) from
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
  have hOpen : IsOpen (Ioo 0 T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  exact velocityJacobian_spatialGradient_enthalpy_inv_sound_of_differentiable t x
    (fun y => (hInt.contDiffAt (hOpen.mem_nhds ⟨ht,mem_univ y⟩)).differentiableAt (by simp))

/-- The global differentiable representative has the same physical
Hessian on each closed-window slice where its values agree. -/
theorem velocityJacobian_spatialGradient_enthalpy_of_slice_representative
    {c representative : SpaceTime → ℝ} (t : ℝ) (x : Space)
    (hc : ∀ y : Space, DifferentiableAt ℝ representative (t,y))
    (hEq : ∀ y : Space, representative (t,y) = c (t,y)) :
    velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (representative z)⁻¹))) (t,x) =
      fderiv ℝ (gradient (fun y : Space => (1-(c (t,y))^2)/2)) x := by
  rw [velocityJacobian_spatialGradient_enthalpy_inv_sound_of_differentiable t x hc]
  have hs : (fun y : Space => (1-(representative (t,y))^2)/2) = fun y => (1-(c (t,y))^2)/2 :=
    funext fun y => by rw [hEq y]
  rw [hs]

end ChaplyginBlowup.Acoustic
