import ChaplyginBlowup.SoundProfileJet

/-! The finite oscillatory ansatz uses the real phase graph, with every
fast derivative and every bilinear coefficient kept. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

abbrev SoundProfile := (SpaceTime × ℝ) → SoundState

def phaseGraph (freq : ℝ) (φ : SpaceTime → ℝ) (z : SpaceTime) : SpaceTime × ℝ := (z,freq * φ z)

def profileSlowJet (V : SoundProfile) (w : SpaceTime × ℝ) : SoundJet :=
  (fderiv ℝ V w).comp (inl ℝ SpaceTime ℝ)

def profileFastJet (V : SoundProfile) (w : SpaceTime × ℝ) (dφ : SpaceTime →L[ℝ] ℝ) : SoundJet :=
  dφ.smulRight (fderiv ℝ V w (0,1))

theorem hasFDerivAt_profile_on_phaseGraph {freq : ℝ} {φ : SpaceTime → ℝ} {V : SoundProfile}
    {z : SpaceTime} (hφ : DifferentiableAt ℝ φ z) (hV : DifferentiableAt ℝ V (phaseGraph freq φ z)) :
    HasFDerivAt (V ∘ phaseGraph freq φ)
      (profileSlowJet V (phaseGraph freq φ z) + freq • profileFastJet V (phaseGraph freq φ z) (fderiv ℝ φ z)) z := by
  have hG := (hasFDerivAt_id z).prodMk (hφ.hasFDerivAt.const_smul freq)
  have h := hV.hasFDerivAt.comp z hG
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro d
  change (fderiv ℝ V (phaseGraph freq φ z)) (d,freq * fderiv ℝ φ z d) =
    (fderiv ℝ V (phaseGraph freq φ z)) (d,0) + freq • ((fderiv ℝ φ z d) • (fderiv ℝ V (phaseGraph freq φ z)) (0,1))
  have he : (d,freq * fderiv ℝ φ z d) = (d,0) + (freq * fderiv ℝ φ z d) • ((0:SpaceTime),(1:ℝ)) := by simp
  rw [he,map_add,map_smul,smul_smul]

set_option maxHeartbeats 6000000 in
theorem soundJetResidual_finite_profiles {ι : Type*} (s : Finset ι)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {freq : ℝ} {V : ι → SoundProfile}
    {z : SpaceTime} (hZ : DifferentiableAt ℝ Z z) (hφ : DifferentiableAt ℝ φ z)
    (hV : ∀ j ∈ s, DifferentiableAt ℝ (V j) (phaseGraph freq φ z)) (a : ι → ℝ) :
    let w := phaseGraph freq φ z
    let Zfreq := fun y => Z y + ∑ j ∈ s, a j • V j (phaseGraph freq φ y)
    let D := fderiv ℝ Z z
    let X := fun j => profileSlowJet (V j) w
    let Y := fun j => profileFastJet (V j) w (fderiv ℝ φ z)
    soundJetResidual (Zfreq z) (fderiv ℝ Zfreq z) =
      soundJetResidual (Z z) D +
      (∑ j ∈ s, a j • (X j (1,0) + soundSpaceOperator (Z z) (X j) + soundSpaceOperator (V j w) D)) +
      (∑ j ∈ s, (freq*a j) • (Y j (1,0) + soundSpaceOperator (Z z) (Y j))) +
      (∑ j ∈ s, ∑ k ∈ s, (a j*a k) • soundSpaceOperator (V j w) (X k)) +
      (∑ j ∈ s, ∑ k ∈ s, (freq*a j*a k) • soundSpaceOperator (V j w) (Y k)) := by
  intro w Zfreq D X Y
  have hJ (j : ι) (hj : j ∈ s) :
      HasFDerivAt (fun y => a j • V j (phaseGraph freq φ y))
        (a j • (X j+freq • Y j)) z :=
    by
      simpa only [Pi.smul_def,Function.comp_def] using
        (hasFDerivAt_profile_on_phaseGraph hφ (hV j hj)).const_smul (a j)
  have hD : fderiv ℝ Zfreq z = D + ∑ j ∈ s, a j • (X j+freq • Y j) :=
    (hZ.hasFDerivAt.add (HasFDerivAt.fun_sum hJ)).fderiv
  have hLinear (j : ι) :
      (a j • (X j+freq • Y j)) (1,0) + soundSpaceOperator (Z z) (a j • (X j+freq • Y j)) +
          soundSpaceOperator (a j • V j w) D =
        a j • (X j (1,0) + soundSpaceOperator (Z z) (X j) + soundSpaceOperator (V j w) D) +
          (freq*a j) • (Y j (1,0) + soundSpaceOperator (Z z) (Y j)) := by
    simp only [map_smul,map_add,LinearMap.smul_apply,add_apply,smul_apply,smul_smul,smul_add]
    module
  have hBilinear (j k : ι) :
      soundSpaceOperator (a j • V j w) (a k • (X k+freq • Y k)) =
        (a j*a k) • soundSpaceOperator (V j w) (X k) +
        (freq*a j*a k) • soundSpaceOperator (V j w) (Y k) := by
    simp only [map_smul,map_add,LinearMap.smul_apply,smul_add,smul_smul]
    module
  change soundJetResidual (Z z + ∑ j ∈ s, a j • V j w) (fderiv ℝ Zfreq z) = _
  rw [hD,soundJetResidual_finset_expand]
  simp only [hLinear,hBilinear,Finset.sum_add_distrib]
  abel

end ChaplyginBlowup.Acoustic
