import ChaplyginBlowup.PhysicalSoundCorrectionConstraints
import ChaplyginBlowup.SoundSymmetricEvolution

/-! A reflected approximate state and a constrained correction give the
two physical parities of the same Newton background. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 6500000 in
theorem closedSoundNewtonTrial_even_odd
    {T freq a R : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ)
    (base z : ScaledSoundCorrectionSpace hT hf b) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hZero : scaledSoundCorrectionConstraint hT hf b z = 0) :
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b
    W base = soundTraceReflection T (W base) →
    (∀ t : Icc (0:ℝ) T, Continuous (fun x => v (t,x))) →
    (∀ t : Icc (0:ℝ) T, Continuous (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
    ∀ (t : Icc (0:ℝ) T) x, c (t,-x) = c (t,x) ∧ v (t,-x) = -v (t,x) := by
  intro W hBase hv hc hRep
  let S := soundTraceReflection T
  have hz : W z = S (W z) := ((scaledSoundCorrectionConstraint_eq_zero_iff hT hf b z).mp hZero).1
  have hAdd : W (base+z) = W base+W z := W.map_add base z
  have hParity : W (base+z) = S (W (base+z)) :=
    hAdd.trans ((congrArg₂ (· + ·) hBase hz).trans
      ((S.map_add (W base) (W z)).symm.trans (congrArg S hAdd.symm)))
  have hCont (t : Icc (0:ℝ) T) : Continuous (fun x => soundPerturbation v c (t,x)) :=
    energyPairMap.continuous.comp (((hc t).sub continuous_const).prodMk (hv t))
  intro t x
  have h := physicalSoundRepresentative_reflection (W (base+z)) hParity
    (fun r y => soundPerturbation v c (r,y)) hCont hRep t x
  have hScalar : c (t,x)-1 = c (t,-x)-1 := congrArg (fun p : AcousticFibre => p.fst) h
  have hVelocity : v (t,x) = -v (t,-x) := congrArg (fun p : AcousticFibre => p.snd) h
  exact ⟨by linarith only [hScalar],
    by simpa only [neg_neg] using (congrArg Neg.neg hVelocity).symm⟩

end ChaplyginBlowup.Acoustic
