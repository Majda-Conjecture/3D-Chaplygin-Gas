import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ScaledSoundNewtonBall

/-! Read the trial's original allowance on an already constructed smooth
correction using its actual graph and the same Carleman bound. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Newton Sobolev TimeSobolev

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 6000000 in
theorem ManuscriptNewtonTrialNeighborhood.geometry_of_carlemanCorrection
    {T freq d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ Cq : ℝ}
    {hT : 0 ≤ T} {hf : 0 < freq} {bLin b N : ℕ}
    {base : ScaledSoundCorrectionSpace hT hf b}
    (trial : ManuscriptNewtonTrialNeighborhood hT hf d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base)
    (z : ScaledSoundCorrectionSpace hT hf b) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (Bg : List Space → Trace T EnergySpace) :
    let I := Icc (0:ℝ) T
    let lower (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT hf 2 (Nat.le_add_right b m)
    let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b
    carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤
      ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) →
    (Cq+γ)*G ≤ (N:ℝ)*Real.log freq →
    scaledSoundCorrectionConstraint hT hf b z = 0 →
    ContDiff ℝ 2 c → ContDiff ℝ 2 v →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t, (trace (base+z) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
    (∀ m t, HasSpatialWeakDerivativesTo m (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) →
    Nonempty (ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg) := by
  intro I lower trace hNorm hGate hConstraint hc hv hcS hvS hGraph hBg hRep
  have hExp : -((N:ℝ)*Real.log freq)+Cq*G ≤ -γ*G := by
    rw [add_mul] at hGate
    linarith only [hGate]
  have hSmall : carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤ ENNReal.ofReal (Real.exp (-γ*G)) :=
    hNorm.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp))
  have hBall : ‖z‖ ≤ Real.exp (-γ*G) :=
    @norm_scaledSoundCorrection_le_of_carlemanOrderNorm T freq ((3/2:ℝ)*G) (-γ*G) hT hf b z hSmall
  have hFinite : carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNorm
  let E : Type := ScaledSoundCorrectionSpace hT hf b
  let H (m : ℕ) : Type := ScaledSoundCorrectionSpace hT hf (b+m)
  let lifts := @exists_orderReadouts_of_carlemanOrderNorm_ne_top E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) H
    (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (H m))) ((3/2:ℝ)*G) freq hf lower z hFinite
  have hLift (m : ℕ) : ∃ w : H m, lower m w = z := ⟨lifts.choose m,lifts.choose_spec m⟩
  exact trial z hBall hConstraint hLift c v Bg hc hv hcS hvS hGraph hBg hRep

end ChaplyginBlowup.Acoustic
