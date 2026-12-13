import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Adapted from OpenAI's Euler/SeparatingTimeDerivative.lean at
f9e8bc5b38b6e212696e8a30e3e91517af887bbd (Apache-2.0). The underlying
time paths are Chaplygin's closed-interval traces and their existing extensions.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.TimeSobolev

variable {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem trace_eq_initial_add_integral_of_observations {T : ℝ} (hT : 0 ≤ T)
    (U D : Trace T E) (L : J → E →L[ℝ] F)
    (hsep : Function.Injective (fun u : E => fun j : J => L j u))
    (hDeriv : ∀ j t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => L j (traceExtension hT U r)) (L j (D ⟨t,ht.1.le,ht.2.le⟩)) t)
    (t : Icc (0:ℝ) T) :
    U t = U (leftEndpoint hT) + ∫ s in (0:ℝ)..(t:ℝ), traceExtension hT D s := by
  apply hsep
  funext j
  let u := fun s : ℝ => L j (traceExtension hT U s)
  let d := fun s : ℝ => L j (traceExtension hT D s)
  have hu : Continuous u := (L j).continuous.comp (U.continuous.comp continuous_projIcc)
  have hD : Continuous (traceExtension hT D) := D.continuous.comp continuous_projIcc
  have hd : Continuous d := (L j).continuous.comp hD
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    hu.continuousOn (f' := d) (fun s hs => by
      have h := hDeriv j s ⟨hs.1,hs.2.trans_le t.property.2⟩
      have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1.le,hs.2.le.trans t.property.2⟩
      have he : d s = L j (D ⟨s,hs'⟩) := by
        simp only [d,traceExtension,projIcc_of_mem hT hs']
      change HasDerivAt u (L j (D ⟨s,hs'⟩)) s at h
      rw [he]
      exact h)
    (hd.intervalIntegrable 0 t)
  have ht : u t = L j (U t) := by simp [u,traceExtension,projIcc_of_mem hT t.property]
  have h₀ : u 0 = L j (U (leftEndpoint hT)) := by
    simp only [u,traceExtension,leftEndpoint,projIcc_of_mem hT (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)]
  change L j (U t) = L j (U (leftEndpoint hT) + ∫ s in (0:ℝ)..(t:ℝ), traceExtension hT D s)
  rw [map_add,← (L j).intervalIntegral_comp_comm (hD.intervalIntegrable 0 t)]
  change L j (U t) = L j (U (leftEndpoint hT)) + ∫ s in (0:ℝ)..(t:ℝ), d s
  rw [hEq,ht,h₀]
  abel

theorem hasDerivWithinAt_trace_of_separating_observations {T : ℝ} (hT : 0 ≤ T)
    (U D : Trace T E) (L : J → E →L[ℝ] F)
    (hsep : Function.Injective (fun u : E => fun j : J => L j u))
    (hDeriv : ∀ j t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => L j (traceExtension hT U r)) (L j (D ⟨t,ht.1.le,ht.2.le⟩)) t)
    (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT U) (D t) (Icc 0 T) t := by
  let q := traceExtension hT D
  have hq : Continuous q := D.continuous.comp continuous_projIcc
  have hqv : q t = D t := by simp [q,traceExtension,projIcc_of_mem hT t.property]
  have h := (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 t)
    (hq.stronglyMeasurableAtFilter volume _) hq.continuousAt).const_add (U (leftEndpoint hT))
  rw [hqv] at h
  apply h.hasDerivWithinAt.congr_of_mem _ t.property
  intro s hs
  have he : traceExtension hT U s = U ⟨s,hs⟩ := by
    simp only [traceExtension,projIcc_of_mem hT hs]
  rw [he]
  exact trace_eq_initial_add_integral_of_observations hT U D L hsep hDeriv ⟨s,hs⟩

end ChaplyginBlowup.TimeSobolev
