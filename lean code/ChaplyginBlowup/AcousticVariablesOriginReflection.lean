import ChaplyginBlowup.HomogeneousPotentialOriginReflection
import ChaplyginBlowup.AcousticKineticNorm
import ChaplyginBlowup.SoundEnergyReflection

/-! The actual acoustic state and force remain in the original
potential-gradient class under reflection. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

def Variables.originReflection (U : Variables ℝ) : Variables ℝ where
  p z := U.p (z.1,-z.2)
  q z := -U.q (z.1,-z.2)
  potential z := U.potential (z.1,-z.2)

theorem Variables.kineticPair_originReflection (U : Variables ℝ) (z : SpaceTime) :
    U.originReflection.kineticPair z = soundFibreReflection (U.kineticPair (z.1,-z.2)) := rfl

set_option maxHeartbeats 8500000 in
theorem Variables.Sobolev.originReflection {T : ℝ} {U : Variables ℝ}
    (hU : U.Sobolev (timeMeasure T)) : U.originReflection.Sobolev (timeMeasure T) := by
  let h := soundSlabReflection_measurePreserving T
  refine ⟨hU.p_meas.comp_measurePreserving h,
    (hU.q_meas.comp_measurePreserving h).neg,hU.potential_meas.comp_measurePreserving h,?_⟩
  filter_upwards [hU.slices] with t ht
  obtain ⟨g,hg,hp⟩ := ht
  let N := Measure.measurePreserving_neg (volume : Measure Space)
  let G : gradientSpace (volume : Measure Space) :=
    ⟨originReflectFields N g.val,originReflectFields_mem_gradientSpace N g.property⟩
  refine ⟨G,?_,?_⟩
  · have hNeg := N.quasiMeasurePreserving.ae_eq_comp hg
    filter_upwards [hNeg,originReflectFields_ae N g.val] with x hx hy
    exact (congrArg Neg.neg hx).trans hy.symm
  · have hNeg := N.quasiMeasurePreserving.ae_eq_comp hp
    have hPot := originReflectPotential_ae (potentialOf g)
    have hPotEq : potentialOf G = originReflectPotential (potentialOf g) := potentialOf_originReflection g
    rw [← hPotEq] at hPot
    exact hNeg.trans hPot.symm

theorem Variables.kineticPair_memLp_originReflection {T : ℝ} {U : Variables ℝ}
    (hU : MemLp U.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space))) :
    MemLp U.originReflection.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)) := by
  have h := soundFibreReflection.comp_memLp' (hU.comp_measurePreserving (soundSlabReflection_measurePreserving T))
  exact (memLp_congr_ae (Eventually.of_forall U.kineticPair_originReflection)).mpr h

theorem Variables.kineticPair_trace_originReflection {T : ℝ} (U : Variables ℝ)
    (W : Trace T EnergySpace)
    (hU : ∀ t : Icc (0:ℝ) T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] W t) :
    ∀ t : Icc (0:ℝ) T, (fun x => U.originReflection.kineticPair (t,x))
      =ᵐ[volume] soundTraceReflection T W t := by
  intro t
  have h := (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae_eq_comp (hU t)
  filter_upwards [h,soundTraceReflection_ae W t] with x hx hw
  rw [U.kineticPair_originReflection,hw]
  exact congrArg soundFibreReflection hx

end ChaplyginBlowup.Acoustic
