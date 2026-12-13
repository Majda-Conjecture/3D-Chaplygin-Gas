import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ClosedSoundNewtonBackground
import ChaplyginBlowup.ScaledSoundNewtonBall

/-! Read the final graph in the same physical neighborhood as the
iterations, with the velocity and sound values of the smooth limit. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 500000 in
set_option maxRecDepth 5500 in
set_option maxHeartbeats 18000000 in
theorem exists_manuscriptNewtonClosedPhysicalState
    {T freq a R G Bbase γ d D ν Cinv κ₀ Qmax ε C dLow Bphys : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (hG : 1 ≤ G) (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2)
    (hR : 1 ≤ R) (bLin b : ℕ) (base z : ScaledSoundCorrectionSpace hT.le hf b)
    (u : Icc (0:ℝ) T → Space → AcousticFibre) (hu : ∀ t, Continuous (u t)) :
    let E := ScaledSoundCorrectionSpace hT.le hf b
    let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le hf (b+m) →L[ℝ] E :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (Bbase*G)) →
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) →
    scaledSoundCorrectionConstraint hT.le hf b z = 0 →
    ManuscriptNewtonTrialNeighborhood hT.le hf d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base →
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) →
    ∃ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (Bg : List Space → Trace T EnergySpace),
      ContDiff ℝ 2 c ∧ ContDiff ℝ 2 v ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd) ∧
      Nonempty (ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg) := by
  intro E P W hBase hz hJ hGeo hRep
  let A := (3/2:ℝ)*G
  let H (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le hf (b+m)
  have hGA : G ≤ A := by dsimp [A]; linarith only [hG]
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT hf 2 (Nat.le_add_right b m)
  have hzFinite : carlemanOrderNorm A freq P z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
  have hTotal : carlemanOrderNorm A freq P (base+z) ≠ ⊤ := by
    have hMono := @carlemanOrderNorm_antitone_radius E (inferInstanceAs (NormedAddCommGroup E))
      (inferInstanceAs (NormedSpace ℝ E)) H (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
      (fun m => inferInstanceAs (NormedSpace ℝ (H m))) G A freq hf.le hGA P base
    have hBase' : carlemanOrderNorm A freq P base ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBase)
        hMono
    have hAdd := @carlemanOrderNorm_add_le E (inferInstanceAs (NormedAddCommGroup E))
      (inferInstanceAs (NormedSpace ℝ E)) H (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
      (fun m => inferInstanceAs (NormedSpace ℝ (H m))) freq A hf P hP base z
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hBase',hzFinite⟩) hAdd
  have hState := exists_closedSoundNewtonBackground_of_finiteCarlemanNorm (radius := A)
    hT hf ha hUpper hR b (base+z) hTotal
  rcases hState with ⟨v,c,U,V,hv,hc,hS,hU₀,_,hV,_,_,hURep,hVRep,_,_,hPc,hPv⟩
  have hUV (t : Icc (0:ℝ) T) : (W (base+z) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x) := by
    have h := hURep t
    rw [hU₀] at h
    exact h
  have hAgreement (t : Icc (0:ℝ) T) : (fun x => soundPerturbation v c (t,x)) = u t := by
    have hEquality : (fun x => soundPerturbation v c (t,x)) =ᵐ[volume] u t := by
      filter_upwards [(hUV t).symm.trans (hRep t)] with x h
      have hread := congrArg (fun y : AcousticFibre => (conjugatingWeight a R x)⁻¹ • y) h
      simpa only [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul] using hread
    have hCont : Continuous (fun x => soundPerturbation v c (t,x)) :=
      energyPairMap.continuous.comp (((hS t).2.continuous.sub continuous_const).prodMk (hS t).1.continuous)
    exact Measure.eq_of_ae_eq hEquality hCont (hu t)
  have hField (t : Icc (0:ℝ) T) x : c (t,x) = (u t x).fst+1 ∧ v (t,x) = (u t x).snd := by
    have h := congrFun (hAgreement t) x
    have hs : c (t,x)-1 = (u t x).fst := congrArg (fun y : AcousticFibre => y.fst) h
    exact ⟨by linarith only [hs],congrArg (fun y : AcousticFibre => y.snd) h⟩
  have hzNorm := norm_scaledSoundCorrection_le_of_carlemanOrderNorm hT.le hf b z hz
  let lifts := @exists_orderReadouts_of_carlemanOrderNorm_ne_top E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) H
    (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (H m))) A freq hf P z hzFinite
  have hzLift (m : ℕ) : ∃ w : ScaledSoundCorrectionSpace hT.le hf (b+m), P m w = z :=
    ⟨lifts.choose m,lifts.choose_spec m⟩
  have hLow := hGeo z hzNorm hJ hzLift c v (V 0) hc hv (fun t => (hS t).2) (fun t => (hS t).1)
    hUV (hV 0) hVRep
  exact ⟨c,v,V 0,hc,hv,hPc,hPv,hField,hLow⟩

end ChaplyginBlowup.Acoustic
