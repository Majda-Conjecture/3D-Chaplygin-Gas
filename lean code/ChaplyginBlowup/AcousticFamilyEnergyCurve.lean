import ChaplyginBlowup.AcousticEnergyCurve
import ChaplyginBlowup.AcousticFamilySourceNorm
import ChaplyginBlowup.AcousticFamilyLimit

/-! The joint energy trace of a finite family of acoustic fields at each prescribed time. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic
open Helmholtz

variable {A : Type*} [Fintype A]

def familyKineticSliceNorm (U : A → Variables ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => familyKinetic U (t,x)) 2 volume

theorem kinetic_slice_meas_of_trace {U : Variables ℝ} {t : ℝ} (h : EnergyTraceAt U t) :
    AEStronglyMeasurable (fun x => U.kinetic (t,x)) volume := by
  obtain ⟨hp,g,hq,_⟩ := h
  have mq := (Lp.aestronglyMeasurable g.val).congr hq.symm
  exact ((hp.1.aemeasurable.pow_const (2:ℕ)).add (mq.norm.aemeasurable.pow_const (2:ℕ))).sqrt.aestronglyMeasurable

theorem kinetic_slice_meas_of_pair {U : Variables ℝ} {t : ℝ} {F : EnergySpace}
    (hF : (fun x => U.kineticPair (t,x)) =ᵐ[volume] F) :
    AEStronglyMeasurable (fun x => U.kinetic (t,x)) volume := by
  apply (Lp.aestronglyMeasurable F).norm.congr
  filter_upwards [hF.symm] with x hx
  change ‖F x‖ = U.kinetic (t,x)
  rw [← U.kineticPair_norm, hx]

theorem familyKineticSliceNorm_tendsto {J : Type*} {V : J → A → Variables ℝ} {U : A → Variables ℝ}
    {l : Filter J} {t : ℝ}
    (hV : ∀ n a, AEStronglyMeasurable (fun x => (V n a).kinetic (t,x)) volume)
    (hU : ∀ a, AEStronglyMeasurable (fun x => (U a).kinetic (t,x)) volume)
    (h : ∀ a, Tendsto (fun n => (V n a).kineticSliceNorm t) l (𝓝 ((U a).kineticSliceNorm t))) :
    Tendsto (fun n => familyKineticSliceNorm (V n) t) l (𝓝 (familyKineticSliceNorm U t)) :=
  componentNorm_l2_tendsto hV hU h

theorem familyKineticSliceNorm_continuousOn {I : Set ℝ} {U : A → Variables ℝ} {F : A → ℝ → EnergySpace}
    (hcont : ∀ a, ContinuousOn (F a) I)
    (hF : ∀ a t, t ∈ I → (fun x => (U a).kineticPair (t,x)) =ᵐ[volume] F a t) :
    ContinuousOn (familyKineticSliceNorm U) I := by
  have hi (a : A) : ContinuousOn (fun t => ((U a).kineticSliceNorm t)^2) I := by
    simpa only [Function.comp_def, ENNReal.rpow_two] using
      (ENNReal.continuous_rpow_const (y := 2)).comp_continuousOn (kineticSliceNorm_continuousOn (hcont a) (hF a))
  have hs : ContinuousOn (fun t => ∑ a, ((U a).kineticSliceNorm t)^2) I :=
    continuousOn_finsetSum _ fun a _ => hi a
  refine ((ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).comp_continuousOn hs).congr ?_
  intro t ht
  exact componentNorm_l2_eq_rpow volume (fun a x => (U a).kinetic (t,x))
    (fun a => kinetic_slice_meas_of_pair (hF a t ht))

/-- Componentwise finiteness implies finiteness of the joint peak on the window. -/
theorem familyKineticSliceNorm_peak_finite {I : Set ℝ} {U : A → Variables ℝ}
    (hm : ∀ a (t : I), AEStronglyMeasurable (fun x => (U a).kinetic (t,x)) volume)
    (hu : ∀ a, (⨆ t : I, (U a).kineticSliceNorm t) ≠ ⊤) :
    (⨆ t : I, familyKineticSliceNorm U t) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun a _ => hu a))
  apply iSup_le
  intro t
  exact (eLpNorm_componentNorm_le_sum volume (fun a x => (U a).kinetic (t,x)) (fun a => hm a t)).trans
    (Finset.sum_le_sum (fun a _ => le_iSup (fun r : I => (U a).kineticSliceNorm r) t))

end ChaplyginBlowup.Acoustic
