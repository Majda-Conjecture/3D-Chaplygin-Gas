import ChaplyginBlowup.ScaledSlabClassicalTimeRate
import ChaplyginBlowup.WeightedSoundPhysicalResidualIdentity
import ChaplyginBlowup.WeightedSoundRestLinearTrace

/-! The continuous finite-order Newton map represents exactly the
physical weighted residual of the current state on every time slice. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 15500000 in
theorem weightedSoundNewtonTrace_ae_physicalResidual
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (hR : 0 < R)
    (b : ℕ) (hb : 3 ≤ b)
    (B : ScaledSoundCorrectionSpace hT.le hf b →L[ℝ]
      ScaledSoundCorrectionSpace hT.le hf b →L[ℝ] Trace T EnergySpace)
    (hB : ∀ (U V : ScaledSoundCorrectionSpace hT.le hf b) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
      Continuous u → ContDiff ℝ ∞ v →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre) =ᵐ[volume] u →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b V t : Space → AcousticFibre) =ᵐ[volume] v →
      (B U V t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v)
    (U : ScaledSoundCorrectionSpace hT.le hf b)
    (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x))
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hvs : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => v (t,x)))
    (hcs : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => c (t,x))) :
    let W (z : SpaceTime) := conjugatingWeight a R z.2 • soundPerturbation v c z
    (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre)
      =ᵐ[volume] fun x => W (t,x)) →
    ∀ t, (((weightedSoundRestLinear hT.le hf b a hR U+B U U) t : EnergySpace) : Space → AcousticFibre)
      =ᵐ[volume] fun x => conjugatingWeight a R x •
        energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1) := by
  intro W hBase t
  have hD (s : Icc (0:ℝ) T) (y : Space) : DifferentiableAt ℝ W (s,y) := by
    have hχ := ((conjugatingWeight_contDiff a R).comp contDiff_snd).differentiable (by simp) ((s:ℝ),y)
    have hP := (energyPairMap.hasFDerivAt.comp ((s:ℝ),y)
      (((hc s y).hasFDerivAt.sub_const (1:ℝ)).prodMk (hv s y).hasFDerivAt)).differentiableAt
    exact hχ.smul hP
  have hS (s : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun y => W (s,y)) :=
    (conjugatingWeight_contDiff a R).smul
      (energyPairMap.contDiff.comp (((hcs s).sub contDiff_const).prodMk (hvs s)))
  have ht := scaledSoundGraph_timeRate_ae_classical hT hf b hb U W hD hBase t
  let L := weightedSoundRestLinear hT.le hf b a hR U
  let Q := B U U
  have hL := weightedSoundRestLinear_ae (a := a) hT.le hf hR b (by omega) U t (fun x => W (t,x))
    (fun x => fderiv ℝ W (t,x) (1,0)) (hS t) (hBase t) ht
  have hQ := hB U U t (fun x => W (t,x)) (fun x => W (t,x)) (hS t).continuous (hS t)
    (hBase t) (hBase t)
  change ((L t+Q t : EnergySpace) : Space → AcousticFibre) =ᵐ[volume] _
  filter_upwards [hL,hQ,Lp.coeFn_add (L t) (Q t)] with x hl hq hAdd
  change (L t+Q t : EnergySpace) x = L t x+Q t x at hAdd
  change L t x = _ at hl
  change Q t x = _ at hq
  rw [hAdd,hl,hq]
  exact (weightedSoundPerturbationResidual_eq_polynomial a R (hv t x) (hc t x)).symm

end ChaplyginBlowup.Acoustic
