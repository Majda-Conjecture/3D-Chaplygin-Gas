import ChaplyginBlowup.ScaledSlabSobolevWordTrace
import ChaplyginBlowup.BoundedSpatialMultiplierTimeDerivative
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.SoundConservativeSpatialTraceRate

/-! The constant-state term of the actual weighted sound residual is
continuous on the same finite graph. Its spatial derivative includes
the logarithmic weight term and its time derivative is the original rate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private def restSoundPrincipal (i : Fin 3) := soundPrincipal (axis i) soundRest

private def restSoundLogWeight (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => conjugatingLogGradient a R x i)
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      (conjugatingLogGradient_contDiff a hR).continuous)
    (|a| * (max 1 R⁻¹)*2)
    (fun x => (PiLp.norm_apply_le (conjugatingLogGradient a R x) i).trans (by
      simpa only [List.map_nil,orderedDerivative,zero_add,Nat.zero_add,one_pow,pow_one] using
        norm_orderedDerivative_conjugatingLogGradient_coordinate_le a hR (n := 0) [] (by simp) x))

private def restPrincipalMultiplier (i : Fin 3) : EnergySpace →L[ℝ] EnergySpace :=
  boundedHilbertSpatialMultiplier (BoundedContinuousFunction.const Space (restSoundPrincipal i))

private def restLogWeightMultiplier (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    EnergySpace →L[ℝ] EnergySpace :=
  boundedHilbertSpatialMultiplier
    ((toSpanSingleton ℝ (restSoundPrincipal i)).compLeftContinuousBounded Space (restSoundLogWeight a hR i))

private def weightedSoundRestDirection {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ)
    (a : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    ScaledSoundCorrectionSpace hT hf b →L[ℝ] Trace T EnergySpace :=
  let I := Icc (0:ℝ) T
  ((restPrincipalMultiplier i).compLeftContinuous ℝ I).comp
      (scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 0 [axis i])-
    ((restLogWeightMultiplier a hR i).compLeftContinuous ℝ I).comp
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b)

/-- The true linear sound residual at the constant state, in weighted coordinates. -/
def weightedSoundRestLinear {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ)
    (a : ℝ) {R : ℝ} (hR : 0 < R) : ScaledSoundCorrectionSpace hT hf b →L[ℝ] Trace T EnergySpace :=
  scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 1 []-
    ∑ i : Fin 3, weightedSoundRestDirection hT hf b a hR i

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 15000000 in
theorem weightedSoundRestLinear_ae
    {T freq a R : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (hR : 0 < R)
    (b : ℕ) (hb : 1 ≤ b) (U : ScaledSoundCorrectionSpace hT hf b)
    (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre) (hu : ContDiff ℝ ∞ u)
    (hu₀ : (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b U t : Space → AcousticFibre)
      =ᵐ[volume] u)
    (hv₀ : (scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 1 [] U t : Space → AcousticFibre)
      =ᵐ[volume] v) :
    (weightedSoundRestLinear hT hf b a hR U t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      v x-(∑ i : Fin 3, soundPrincipal (axis i) soundRest
        (directional (axis i) u x-(conjugatingLogGradient a R x i) • u x)) := by
  let P (i : Fin 3) := weightedSoundRestDirection hT hf b a hR i U t
  let W := scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 1 [] U t
  let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b U t
  have hD (i : Fin 3) : (P i : Space → AcousticFibre) =ᵐ[volume] fun x =>
      soundPrincipal (axis i) soundRest
        (directional (axis i) u x-(conjugatingLogGradient a R x i) • u x) := by
    let D := scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 0 [axis i] U t
    have hUBase : (scaledSlabSobolevWordTrace (E := AcousticFibre) hT hf 2 b 0 [] U t :
        Space → AcousticFibre) =ᵐ[volume] u := by rwa [scaledSlabSobolevWordTrace_zero_nil]
    have hUder : (D : Space → AcousticFibre) =ᵐ[volume] directional (axis i) u :=
      (scaledSlabSobolevWordTrace_weak hT hf 2 b U 0 t).ae_eq_orderedDerivative_of_smoothBase
        hu hUBase [axis i] hb
    have hA : (restPrincipalMultiplier i D : Space → AcousticFibre) =ᵐ[volume] fun x =>
        restSoundPrincipal i (D x) := boundedHilbertSpatialMultiplier_ae _ _
    have hG : (restLogWeightMultiplier a hR i Z : Space → AcousticFibre) =ᵐ[volume] fun x =>
        (conjugatingLogGradient a R x i) • restSoundPrincipal i (Z x) := by
      let F := (toSpanSingleton ℝ (restSoundPrincipal i)).compLeftContinuousBounded Space
        (restSoundLogWeight a hR i)
      filter_upwards [boundedHilbertSpatialMultiplier_ae F Z] with x hx
      change boundedHilbertSpatialMultiplier F Z x = _
      rw [hx]
      change ((restSoundLogWeight a hR i) x • restSoundPrincipal i) (Z x) = _
      rfl
    change ((restPrincipalMultiplier i D-restLogWeightMultiplier a hR i Z : EnergySpace) :
      Space → AcousticFibre) =ᵐ[volume] _
    filter_upwards [hA,hG,hUder,hu₀,Lp.coeFn_sub (restPrincipalMultiplier i D) (restLogWeightMultiplier a hR i Z)]
      with x hAx hGx hd hz hSub
    change (restPrincipalMultiplier i D-restLogWeightMultiplier a hR i Z) x =
      restPrincipalMultiplier i D x-restLogWeightMultiplier a hR i Z x at hSub
    rw [hSub,hAx,hGx,hd]
    change Z x = u x at hz
    rw [hz]
    simp only [restSoundPrincipal,map_sub,map_smul]
  have hW : weightedSoundRestLinear hT hf b a hR U t = W-∑ i : Fin 3, P i := by
    simp only [weightedSoundRestLinear,sub_apply,sum_apply,ContinuousMap.sub_apply,ContinuousMap.sum_apply,W,P]
  rw [hW]
  filter_upwards [hv₀,ae_all_iff.mpr hD,Lp.coeFn_sub W (∑ i : Fin 3, P i),
    Lp.coeFn_fun_finsetSum Finset.univ P] with x hv hAll hSub hSum
  change W x = v x at hv
  change (W-(∑ i : Fin 3, P i)) x = W x-(∑ i : Fin 3, P i) x at hSub
  change _ = ∑ i : Fin 3, P i x at hSum
  rw [hSub,hv,hSum]
  simp only [hAll]

end ChaplyginBlowup.Acoustic
