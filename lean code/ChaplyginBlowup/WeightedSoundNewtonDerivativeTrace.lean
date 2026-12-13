import ChaplyginBlowup.WeightedSoundNewtonResidualTrace
import ChaplyginBlowup.SoundLinearizationFromResidualTrace

/-! The derivative of the finite-base Newton map is the actual linearized
sound operator on the same correction and the same current background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 18500000 in
theorem weightedSoundNewtonDerivative_ae_linearization
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (hR : 0 < R)
    (b : ℕ) (hb : 3 ≤ b)
    (B : ScaledSoundCorrectionSpace hT.le hf b →L[ℝ]
      ScaledSoundCorrectionSpace hT.le hf b →L[ℝ] Trace T EnergySpace)
    (hB : ∀ (U V : ScaledSoundCorrectionSpace hT.le hf b) (t : Icc (0:ℝ) T) (u v : Space → AcousticFibre),
      Continuous u → ContDiff ℝ ∞ v →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre) =ᵐ[volume] u →
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b V t : Space → AcousticFibre) =ᵐ[volume] v →
      (B U V t : Space → AcousticFibre) =ᵐ[volume] weightedSoundBilinearValue a R u v)
    (U H : ScaledSoundCorrectionSpace hT.le hf b)
    (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x))
    (hw : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ w (t,x))
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hs : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ s (t,x))
    (hvS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => v (t,x)))
    (hwS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => w (t,x)))
    (hcS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => c (t,x)))
    (hsS : ∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x => s (t,x))) :
    let χ := conjugatingWeight a R
    (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b U t : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x • soundPerturbation v c (t,x)) →
    (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b H t : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x • energyPairMap (s (t,x),w (t,x))) →
    ∀ t, (((weightedSoundRestLinear hT.le hf b a hR H+B U H+B H U) t : EnergySpace) : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x •
        energyPairMap ((soundLinearization v c w s (t,x)).2,(soundLinearization v c w s (t,x)).1) := by
  intro χ hU hH t
  let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
  let L := weightedSoundRestLinear hT.le hf b a hR
  let N₀ : Trace T EnergySpace := L U+B U U
  let N₁ : Trace T EnergySpace := L (U+H)+B (U+H) (U+H)
  have hShift (r : Icc (0:ℝ) T) : (W (U+H) r : Space → AcousticFibre) =ᵐ[volume]
      fun x => χ x • soundPerturbation (v+w) (c+s) (r,x) := by
    have hMap : W (U+H) r = W U r+W H r :=
      congrArg (fun f : Trace T EnergySpace => f r) (W.map_add U H)
    rw [hMap]
    have hu : (W U r : Space → AcousticFibre) =ᵐ[volume]
        fun x => χ x • soundPerturbation v c (r,x) := hU r
    have hh : (W H r : Space → AcousticFibre) =ᵐ[volume]
        fun x => χ x • energyPairMap (s (r,x),w (r,x)) := hH r
    filter_upwards [hu,hh,Lp.coeFn_add (W U r) (W H r)] with x hx hy hSum
    change (W U r+W H r) x = W U r x+W H r x at hSum
    change W U r x = _ at hx
    change W H r x = _ at hy
    rw [hSum,hx,hy,← smul_add,soundPerturbation,← map_add]
    have hEq : (c (r,x)-1+s (r,x),v (r,x)+w (r,x)) =
        (c (r,x)+s (r,x)-1,v (r,x)+w (r,x)) := Prod.ext (by ring) rfl
    exact congrArg (fun z : ℝ × Space => χ x • energyPairMap z) hEq
  have hNu : (N₀ t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1) :=
    weightedSoundNewtonTrace_ae_physicalResidual (a := a) hT hf hR b hb B hB U v c hv hc hvS hcS hU t
  have hNp : (N₁ t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundResidual (v+w) (c+s) (t,x)).2,(soundResidual (v+w) (c+s) (t,x)).1) :=
    weightedSoundNewtonTrace_ae_physicalResidual (a := a) hT hf hR b hb B hB (U+H)
      (v+w) (c+s) (fun r x => (hv r x).add (hw r x)) (fun r x => (hc r x).add (hs r x))
      (fun r => (hvS r).add (hwS r)) (fun r => (hcS r).add (hsS r)) hShift t
  let G (x : Space) := χ x • energyPairMap (s (t,x),w (t,x))
  have hG : ContDiff ℝ ∞ G :=
    (conjugatingWeight_contDiff a R).smul (energyPairMap.contDiff.comp ((hsS t).prodMk (hwS t)))
  have hBHH : (B H H t : Space → AcousticFibre) =ᵐ[volume]
      weightedSoundBilinearValue a R G G :=
    hB H H t G G hG.continuous hG (hH t) (hH t)
  have hPoint (x : Space) : weightedSoundBilinearValue a R G G x = χ x •
      energyPairMap ((soundQuadraticResidual w s (t,x)).2,(soundQuadraticResidual w s (t,x)).1) :=
    weightedSoundBilinearValue_self_eq_quadraticResidual a R
      (w := w) (s := s) (p := ((t:ℝ),x)) (hw t x) (hs t x)
  have hQ : (B H H t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundQuadraticResidual w s (t,x)).2,(soundQuadraticResidual w s (t,x)).1) :=
    hBHH.trans (Eventually.of_forall hPoint)
  have hEq : L H+B U H+B H U = N₁-N₀-B H H := by
    have hL : L (U+H) = L U+L H := L.map_add U H
    have hLeft : B (U+H) = B U+B H := B.map_add U H
    have hRightU : B U (U+H) = B U U+B U H := (B U).map_add U H
    have hRightH : B H (U+H) = B H U+B H H := (B H).map_add U H
    simp only [N₀,N₁,hL,hLeft,ContinuousLinearMap.add_apply,hRightU,hRightH]
    abel
  have hTrace := weightedSoundLinearization_ae_of_three_traces N₀ N₁ (B H H) t χ v w c s
    (hv t) (hw t) (hc t) (hs t) hNu hNp hQ
  let Represents (N : Trace T EnergySpace) : Prop :=
    (N t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x •
      energyPairMap ((soundLinearization v c w s (t,x)).2,(soundLinearization v c w s (t,x)).1)
  exact Eq.mp (congrArg Represents hEq.symm) hTrace

end ChaplyginBlowup.Acoustic
