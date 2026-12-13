import ChaplyginBlowup.SoundProfileKnownSource
import ChaplyginBlowup.OpenAIGeometry.CompactParameterIntegral
import ChaplyginBlowup.ProfileAngularPrimitive

/-! The mean of the true slow linearization is the linearization of the
mean profile. The fast symbol has zero angular mean on periodic profiles. -/

noncomputable section

open ContinuousLinearMap MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle EulerCompactParameterIntegral

def profileLinearized (Z : SpaceTime → SoundState) (V : SoundProfile)
    (z : SpaceTime × ℝ) : SoundState :=
  soundJetResidual (Z z.1) (profileSlowJet V z) +
    soundSpaceOperator (V z) (fderiv ℝ Z z.1)

private theorem averageOf_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : ℝ) (A : E →L[ℝ] F) {f : ℝ → E} (hf : Continuous f) :
    averageOf P (fun θ => A (f θ)) = A (averageOf P f) := by
  unfold averageOf
  rw [A.intervalIntegral_comp_comm (hf.intervalIntegrable _ _),map_smul]

theorem profileSlowJet_average {P : ℝ} (hP : 0 ≤ P)
    {V : SoundProfile} (hV : ContDiff ℝ ∞ V) (z : SpaceTime) :
    fderiv ℝ (fun x => averageOf P (fun θ => V (x,θ))) z =
      averageOf P (fun θ => profileSlowJet V (z,θ)) :=
  ((integral_hasFDerivAt 0 P hP V hV z).const_smul P⁻¹).fderiv

theorem profileLinearized_average {P : ℝ} (hP : 0 ≤ P)
    (Z : SpaceTime → SoundState) {V : SoundProfile} (hV : ContDiff ℝ ∞ V)
    (z : SpaceTime) :
    averageOf P (fun θ => profileLinearized Z V (z,θ)) =
      soundJetResidual (Z z) (fderiv ℝ (fun x => averageOf P (fun θ => V (x,θ))) z) +
        soundSpaceOperator (averageOf P (fun θ => V (z,θ))) (fderiv ℝ Z z) := by
  let A : SoundJet →L[ℝ] SoundState :=
    (ContinuousLinearMap.apply ℝ SoundState (1,0)) +
      (soundSpaceOperator (Z z)).toContinuousLinearMap
  let B₀ : SoundState →ₗ[ℝ] SoundState :=
    { toFun := fun w => soundSpaceOperator w (fderiv ℝ Z z)
      map_add' := by intro a b; rw [map_add,LinearMap.add_apply]
      map_smul' := by intro r a; rw [map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  let B := B₀.toContinuousLinearMap
  have hPz : Continuous (fun θ : ℝ => (z,θ)) := continuous_const.prodMk continuous_id
  have hJ : Continuous (fun θ => profileSlowJet V (z,θ)) :=
    (parameterDerivative_contDiff V hV).continuous.comp hPz
  have hW : Continuous (fun θ : ℝ => V (z,θ)) := hV.continuous.comp hPz
  have hAJ : Continuous (fun θ => A (profileSlowJet V (z,θ))) := A.continuous.comp hJ
  have hBW : Continuous (fun θ => B (V (z,θ))) := B.continuous.comp hW
  rw [profileSlowJet_average hP hV z]
  change averageOf P (fun θ => A (profileSlowJet V (z,θ)) + B (V (z,θ))) =
    A (averageOf P (fun θ => profileSlowJet V (z,θ))) + B (averageOf P (fun θ => V (z,θ)))
  have hSum : averageOf P (fun θ => A (profileSlowJet V (z,θ)) + B (V (z,θ))) =
      averageOf P (fun θ => A (profileSlowJet V (z,θ))) +
        averageOf P (fun θ => B (V (z,θ))) := by
    unfold averageOf
    rw [intervalIntegral.integral_add (hAJ.intervalIntegrable 0 P) (hBW.intervalIntegrable 0 P),smul_add]
  rw [hSum,averageOf_map P A hJ,averageOf_map P B hW]

private theorem continuous_profileAngleDerivative_slice {V : SoundProfile}
    (hV : ContDiff ℝ ∞ V) (z : SpaceTime) :
    Continuous (fun θ => profileAngleDerivative V (z,θ)) :=
  (hV.continuous_fderiv_apply (by simp)).comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)

set_option backward.isDefEq.respectTransparency false in
theorem profileAngleDerivative_average_zero {P : ℝ} {V : SoundProfile}
    (hV : ContDiff ℝ ∞ V) (z : SpaceTime) (hPer : Function.Periodic (fun θ => V (z,θ)) P) :
    averageOf P (fun θ => profileAngleDerivative V (z,θ)) = 0 := by
  have hD (θ : ℝ) := ((hV.differentiable (by simp)) (z,θ)).hasFDerivAt.comp θ
    (hasFDerivAt_prodMk_right z θ)
  have hC := continuous_profileAngleDerivative_slice hV z
  unfold averageOf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => V (z,q))
    (f' := fun q => profileAngleDerivative V (z,q))
    (fun θ _ => by simpa only [Function.comp_def,profileAngleDerivative,comp_apply,inr_apply]
      using (hD θ).hasDerivAt) (hC.intervalIntegrable _ _)]
  have h := hPer 0
  simp only [zero_add] at h
  rw [h,sub_self,smul_zero]

private def phaseExchangeMap (m : Space) : SoundState →L[ℝ] SoundState :=
  ((toSpanSingleton ℝ m).comp (ContinuousLinearMap.snd ℝ Space ℝ)).prod
    ((innerSL ℝ m).comp (ContinuousLinearMap.fst ℝ Space ℝ))

private theorem phaseExchangeMap_apply (m : Space) (V : SoundState) :
    phaseExchangeMap m V = soundExchange m V := rfl

/-- An angle-independent factor of the fast source contributes zero
to the current mean equation. -/
theorem profileFastProduct_fixed_average_zero {P : ℝ} {V : SoundProfile}
    (hV : ContDiff ℝ ∞ V) (z : SpaceTime) (hPer : Function.Periodic (fun θ => V (z,θ)) P)
    (m : Space) (U : SoundState) :
    averageOf P (fun θ => profileFastProduct m U (profileAngleDerivative V (z,θ))) = 0 := by
  let A : SoundState →L[ℝ] SoundState :=
    ⟪m,U.fst⟫_ℝ • ContinuousLinearMap.id ℝ SoundState-U.snd • phaseExchangeMap m
  have hA (W : SoundState) : A W = profileFastProduct m U W := by
    simp only [A,sub_apply,smul_apply,id_apply,phaseExchangeMap_apply,profileFastProduct]
  simp_rw [← hA]
  rw [averageOf_map P A (continuous_profileAngleDerivative_slice hV z),
    profileAngleDerivative_average_zero hV z hPer,map_zero]

theorem profileFastProduct_average_of_mean_add {P : ℝ} {V : SoundProfile}
    (hV : ContDiff ℝ ∞ V) (z : SpaceTime) (hPer : Function.Periodic (fun θ => V (z,θ)) P)
    (m : Space) (U : SoundState) {W : ℝ → SoundState} (hW : Continuous W) :
    averageOf P (fun θ => profileFastProduct m (U+W θ) (profileAngleDerivative V (z,θ))) =
      averageOf P (fun θ => profileFastProduct m (W θ) (profileAngleDerivative V (z,θ))) := by
  let D (θ : ℝ) := profileAngleDerivative V (z,θ)
  let f (θ : ℝ) := profileFastProduct m U (D θ)
  let g (θ : ℝ) := profileFastProduct m (W θ) (D θ)
  have hD : Continuous D := continuous_profileAngleDerivative_slice hV z
  have hX : Continuous (fun θ => soundExchange m (D θ)) :=
    (phaseExchangeMap m).continuous.comp hD
  have hf : Continuous f := by
    simpa only [f,profileFastProduct,Pi.smul_def',Pi.sub_def] using
      (((continuous_const (y := ⟪m,U.fst⟫_ℝ)).smul hD).sub
        ((continuous_const (y := U.snd)).smul hX))
  have hInner : Continuous (fun θ => ⟪m,(W θ).fst⟫_ℝ) :=
    (continuous_const (y := m)).inner hW.fst
  have hg : Continuous g := by
    simpa only [g,profileFastProduct,Pi.smul_def',Pi.sub_def] using
      ((hInner.smul hD).sub (hW.snd.smul hX))
  have hAdd (θ : ℝ) : profileFastProduct m (U+W θ) (D θ) = f θ+g θ := by
    simp only [profileFastProduct,f,g,Prod.fst_add,Prod.snd_add,inner_add_right,add_smul]
    abel
  change averageOf P (fun θ => profileFastProduct m (U+W θ) (D θ)) = averageOf P g
  simp_rw [hAdd]
  have hZero : averageOf P f = 0 := profileFastProduct_fixed_average_zero hV z hPer m U
  unfold averageOf at *
  rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 P) (hg.intervalIntegrable 0 P),
    smul_add,hZero,zero_add]

end ChaplyginBlowup.Acoustic
