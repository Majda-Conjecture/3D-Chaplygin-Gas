import ChaplyginBlowup.SeedSlowProductComponentGrades

/-! Continuous linear maps for the actual fast product. Put the phase
normal last so that spatial and angular derivatives can first be
estimated on the two oscillatory factors alone. -/
noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

def profileFastProductAtNormal (m : Space) : SoundState →L[ℝ] SoundState →L[ℝ] SoundState :=
  let πv := fst ℝ Space ℝ
  let πc := snd ℝ Space ℝ
  let exchange := ((toSpanSingleton ℝ m).comp πc).prod ((innerSL ℝ m).comp πv)
  (lsmul ℝ ℝ (E := SoundState)).comp ((innerSL ℝ m).comp πv)-πc.smulRight exchange

theorem profileFastProductAtNormal_apply (m : Space) (U W : SoundState) :
    profileFastProductAtNormal m U W = profileFastProduct m U W := rfl

private def fastInNormal (U W : SoundState) : Space →L[ℝ] SoundState :=
  (innerSL ℝ U.fst).smulRight W-
    U.snd • ((W.snd • ContinuousLinearMap.id ℝ Space).prod (innerSL ℝ W.fst))

private theorem fastAsFunctionOfNormal (U W : SoundState) (m : Space) :
    fastInNormal U W m = profileFastProductAtNormal m U W := by
  change ⟪U.fst,m⟫_ℝ • W-U.snd • (W.snd • m,⟪W.fst,m⟫_ℝ) =
    ⟪m,U.fst⟫_ℝ • W-U.snd • (W.snd • m,⟪m,W.fst⟫_ℝ)
  rw [real_inner_comm U.fst m,real_inner_comm W.fst m]

def periodicFastProductForm : SoundState →L[ℝ] SoundState →L[ℝ] Space →L[ℝ] SoundState :=
  let L : Space →ₗ[ℝ] SoundState →L[ℝ] SoundState →L[ℝ] SoundState := {
    toFun := profileFastProductAtNormal
    map_add' := by
      intro m n
      apply ContinuousLinearMap.ext
      intro U
      apply ContinuousLinearMap.ext
      intro W
      change profileFastProductAtNormal (m+n) U W = profileFastProductAtNormal m U W+profileFastProductAtNormal n U W
      simp only [← fastAsFunctionOfNormal,map_add]
    map_smul' := by
      intro c m
      apply ContinuousLinearMap.ext
      intro U
      apply ContinuousLinearMap.ext
      intro W
      change profileFastProductAtNormal (c • m) U W = c • profileFastProductAtNormal m U W
      simp only [← fastAsFunctionOfNormal,map_smul] }
  let C : Space →L[ℝ] SoundState →L[ℝ] SoundState →L[ℝ] SoundState :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Space)
      (F' := SoundState →L[ℝ] SoundState →L[ℝ] SoundState) L
  (flipₗᵢ ℝ Space SoundState SoundState).toContinuousLinearEquiv.toContinuousLinearMap.comp C.flip

theorem periodicFastProductForm_apply (U W : SoundState) (m : Space) :
    periodicFastProductForm U W m = profileFastProduct m U W := rfl

end ChaplyginBlowup.Seed
