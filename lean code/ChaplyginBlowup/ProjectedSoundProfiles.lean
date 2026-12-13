import ChaplyginBlowup.SoundNewtonRemainder
import ChaplyginBlowup.AcousticMaterialLaplacian
import ChaplyginBlowup.Ray
import ChaplyginBlowup.SoundProfileMean

/-! Projecting the profile equations removes time derivatives of the
longitudinal component from the transverse forcing, and conversely. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 2600000 in
private theorem soundSpaceOperator_of_own_jet {w : SpaceTime → Space} {σ : SpaceTime → ℝ}
    {z : SpaceTime} (hw : DifferentiableAt ℝ w z) (hσ : DifferentiableAt ℝ σ z) :
    soundSpaceOperator (w z,σ z) (fderiv ℝ (fun y => (w y,σ y)) z) =
      soundQuadraticResidual w σ z := by
  let D := fderiv ℝ (fun y => (w y,σ y)) z
  have hD (d : SpaceTime) : D d = (fderiv ℝ w z d,fderiv ℝ σ z d) := by
    rw [show D = _ from (hw.hasFDerivAt.prodMk hσ.hasFDerivAt).fderiv]
    rfl
  have he : soundResidual w σ z = D (1,0)+soundQuadraticResidual w σ z := by
    have ht : (1,w z) = ((1:ℝ),0)+(0,w z) := by simp
    rw [hD,soundResidual,soundQuadraticResidual,materialDerivative,materialDerivative,
      ht,map_add,map_add,velocityJacobian_apply hw]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,directional] <;> abel
  have h := soundJetResidual_eq_soundResidual hw hσ
  rw [he] at h
  change D (1,0)+soundSpaceOperator (w z,σ z) D = D (1,0)+soundQuadraticResidual w σ z at h
  exact add_left_cancel h

set_option maxHeartbeats 3800000 in
theorem profileLinearized_eq_slice {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {V : SoundProfile} {z : SpaceTime} {θ : ℝ}
    (hv : DifferentiableAt ℝ v z) (hc : DifferentiableAt ℝ c z)
    (hV : DifferentiableAt ℝ V (z,θ)) :
    profileLinearized (fun y => (v y,c y)) V (z,θ) =
      soundLinearization v c (fun y => (V (y,θ)).fst) (fun y => (V (y,θ)).snd) z := by
  let w (y : SpaceTime) := (V (y,θ)).fst
  let σ (y : SpaceTime) := (V (y,θ)).snd
  let Z (y : SpaceTime) := (v y,c y)
  let W (y : SpaceTime) := (w y,σ y)
  let A := fderiv ℝ Z z
  let B := fderiv ℝ W z
  have hW : HasFDerivAt W (profileSlowJet V (z,θ)) z := by
    change HasFDerivAt (V ∘ fun y : SpaceTime => (y,θ))
      ((fderiv ℝ V (z,θ)).comp (inl ℝ SpaceTime ℝ)) z
    exact hV.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z θ)
  have hw : DifferentiableAt ℝ w z := hW.differentiableAt.fst
  have hσ : DifferentiableAt ℝ σ z := hW.differentiableAt.snd
  have hJet : fderiv ℝ (fun y => (v y+w y,c y+σ y)) z = A+B :=
    ((hv.prodMk hc).hasFDerivAt.add hW.differentiableAt.hasFDerivAt).fderiv
  have hExp : soundJetResidual (Z z+W z) (A+B) =
      soundJetResidual (Z z) A+
        (soundJetResidual (Z z) B+soundSpaceOperator (W z) A)+soundSpaceOperator (W z) B := by
    simp only [soundJetResidual,add_apply,map_add,LinearMap.add_apply]
    abel
  have hSum := soundJetResidual_eq_soundResidual (hv.add hw) (hc.add hσ)
  change soundJetResidual (Z z+W z) (fderiv ℝ (fun y => (v y+w y,c y+σ y)) z) =
    soundResidual (fun y => v y+w y) (fun y => c y+σ y) z at hSum
  rw [hJet,soundResidual_add_eq hv hw hc hσ] at hSum
  have hBase : soundJetResidual (Z z) A = soundResidual v c z := soundJetResidual_eq_soundResidual hv hc
  have hQuad : soundSpaceOperator (W z) B = soundQuadraticResidual w σ z :=
    soundSpaceOperator_of_own_jet hw hσ
  rw [hExp,hBase,hQuad] at hSum
  change soundJetResidual (Z z) (profileSlowJet V (z,θ))+soundSpaceOperator (W z) A =
    soundLinearization v c w σ z
  rw [← hW.fderiv]
  exact add_left_cancel (add_right_cancel hSum)

def phaseLongitudinal (m : Space) : Space →L[ℝ] Space :=
  (‖m‖^2)⁻¹ • ((toSpanSingleton ℝ m).comp (innerSL ℝ m))

def phaseTransverse (m : Space) : Space →L[ℝ] Space :=
  1-phaseLongitudinal m

theorem phaseLongitudinal_apply (m a : Space) :
    phaseLongitudinal m a = (⟪m,a⟫/‖m‖^2) • m := by
  rw [phaseLongitudinal,smul_apply,comp_apply,toSpanSingleton_apply,innerSL_apply_apply,smul_smul]
  congr 1
  ring

theorem phaseTransverse_self {m : Space} (hm : m ≠ 0) :
    phaseTransverse m m = 0 := by
  have h : ‖m‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hm)
  rw [phaseTransverse,sub_apply,phaseLongitudinal_apply,real_inner_self_eq_norm_sq,div_self h,one_smul]
  change m-m = 0
  exact sub_self m

theorem phaseTransverse_eq_self_of_perp {m q : Space} (h : ⟪m,q⟫ = 0) :
    phaseTransverse m q = q := by
  rw [phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply,h,
    zero_div,zero_smul,sub_zero]

theorem phaseTransverse_eq_zero_iff {m q : Space} (hm : m ≠ 0) :
    phaseTransverse m q = 0 ↔ ∃ b : ℝ, q = b • m := by
  constructor
  · intro h
    rw [phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply] at h
    exact ⟨_,sub_eq_zero.mp h⟩
  · rintro ⟨b,rfl⟩
    rw [map_smul,phaseTransverse_self hm,smul_zero]

theorem phaseTransverse_forced_amplitude {v w : SpaceTime → Space} {c : SpaceTime → ℝ}
    {m f : Space} {z : SpaceTime} (hm : m ≠ 0) (hf : ⟪m,f⟫ = 0)
    (hD : materialDerivative v w z = Ray.amplitudeRhs (velocityJacobian v z) m (w z)+f) :
    phaseTransverse m (soundLinearization v c w 0 z).fst = f := by
  let A := velocityJacobian v z
  have h0 : spatialGradient (fun y => c y*(0:SpaceTime → ℝ) y) z = 0 := by
    simp [spatialGradient,mul_zero]
  change phaseTransverse m (materialDerivative v w z+A (w z)-
    spatialGradient (fun y => c y*(0:SpaceTime → ℝ) y) z) = f
  rw [h0,sub_zero,hD,Ray.amplitudeRhs]
  have h : -(A (w z))+(2*⟪m,A (w z)⟫/‖m‖^2) • m+f+A (w z) =
      (2*⟪m,A (w z)⟫/‖m‖^2) • m+f := by abel
  rw [h,map_add,map_smul,phaseTransverse_self hm,smul_zero,zero_add,
    phaseTransverse_eq_self_of_perp hf]

/-- The physical angular transport removes the transverse component of
the actual coefficient. The remaining velocity is longitudinal, so the
next scalar acoustic primitive can remove the full residual. -/
theorem longitudinal_remainder_of_forced_amplitude
    {v w : SpaceTime → Space} {c : SpaceTime → ℝ} {m R : Space} {z : SpaceTime}
    (hm : m ≠ 0)
    (hD : materialDerivative v w z =
      Ray.amplitudeRhs (velocityJacobian v z) m (w z)-phaseTransverse m R) :
    ∃ b : ℝ, (soundLinearization v c w 0 z).fst+R = b • m := by
  have hOrth : ⟪m,-phaseTransverse m R⟫ = 0 := by
    rw [inner_neg_right,phaseTransverse,sub_apply,one_apply_eq_self,phaseLongitudinal_apply,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm)),sub_self,neg_zero]
  have hD' : materialDerivative v w z =
      Ray.amplitudeRhs (velocityJacobian v z) m (w z)+(-phaseTransverse m R) := by
    simpa only [sub_eq_add_neg] using hD
  apply (phaseTransverse_eq_zero_iff hm).mp
  rw [map_add,phaseTransverse_forced_amplitude (c := c) hm hOrth hD',neg_add_cancel]

theorem phaseTransverse_longitudinal_profile {v m : SpaceTime → Space}
    {c l s : SpaceTime → ℝ} {z : SpaceTime}
    (hm : m z ≠ 0) (hM : DifferentiableAt ℝ m z) (hL : DifferentiableAt ℝ l z)
    (hMove : materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) :
    phaseTransverse (m z) (soundLinearization v c (fun y => l y • m y) s z).fst =
      phaseTransverse (m z)
        (l z • (velocityJacobian v z-(velocityJacobian v z).adjoint) (m z) -
          spatialGradient (fun y => c y*s y) z) := by
  have hD : materialDerivative v (fun y => l y • m y) z =
      l z • materialDerivative v m z+materialDerivative v l z • m z := by
    unfold materialDerivative
    rw [fderiv_fun_smul hL hM,add_apply,smul_apply,smulRight_apply]
  let P := phaseTransverse (m z)
  let M := velocityJacobian v z
  change P (materialDerivative v (fun y => l y • m y) z+M (l z • m z) -
    spatialGradient (fun y => c y*s y) z) =
    P (l z • (M-M.adjoint) (m z)-spatialGradient (fun y => c y*s y) z)
  rw [hD,hMove,map_smul,sub_apply,smul_sub,smul_neg]
  simp only [map_sub,map_add,map_smul,map_neg,show P (m z) = 0 from phaseTransverse_self hm,
    smul_zero,add_zero]
  abel

set_option maxHeartbeats 8500000 in
theorem phaseLongitudinal_transverse_profile {O : Set SpaceTime} (hO : IsOpen O)
    {v m a : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime} (hz : z ∈ O)
    (hM : DifferentiableAt ℝ m z) (hA : DifferentiableAt ℝ a z)
    (hPerp : EqOn (fun y => ⟪m y,a y⟫) 0 O)
    (hMove : materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) :
    phaseLongitudinal (m z) (soundLinearization v c a 0 z).fst =
      (2*⟪m z,velocityJacobian v z (a z)⟫/‖m z‖^2) • m z := by
  let d : SpaceTime := (1,v z)
  have h := directional_congr hO d hPerp hz
  have h₀ : directional d (fun y => ⟪m y,a y⟫) z = 0 := by
    rw [h]
    simp [directional]
  have hDer : directional d (fun y => ⟪m y,a y⟫) z =
      ⟪materialDerivative v m z,a z⟫+⟪m z,materialDerivative v a z⟫ := by
    have hh := (hM.hasFDerivAt.inner ℝ hA.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => ⟪m y,a y⟫) z d = _
    rw [hh,comp_apply,prod_apply,fderivInnerCLM_apply]
    exact add_comm _ _
  rw [hDer,hMove,inner_neg_left,adjoint_inner_left] at h₀
  have hInner : ⟪m z,materialDerivative v a z⟫ = ⟪m z,velocityJacobian v z (a z)⟫ := by
    linarith only [h₀]
  have hZero : spatialGradient (fun y => c y*(0:SpaceTime → ℝ) y) z = 0 := by
    simp [spatialGradient,mul_zero]
  change phaseLongitudinal (m z)
    (materialDerivative v a z+velocityJacobian v z (a z) -
      spatialGradient (fun y => c y*(0:SpaceTime → ℝ) y) z) = _
  rw [hZero,sub_zero,phaseLongitudinal_apply,inner_add_right,hInner,← two_mul]

end ChaplyginBlowup.Acoustic
