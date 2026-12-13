import ChaplyginBlowup.AcousticClosedFamilyRadial
import ChaplyginBlowup.AcousticClosure

/-! Finiteness of a family energy budget follows from finiteness of its
actual individual spatial approximations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 2100000 in
/-- The finite-array energy and local-energy norms are finite for the
same compact physical slices. The cardinality enters only the
finiteness proof, and gives no factor to the quantitative bound. -/
theorem family_acoustic_norms_finite_of_components {A : Type*} [Fintype A] {T : ℝ}
    {p ψ : A → SpaceTime → ℝ}
    (hp : ∀ a t, t ∈ Icc 0 T → Continuous (fun x => p a (t,x)))
    (hψ : ∀ a t, t ∈ Icc 0 T → ContDiff ℝ ∞ (fun x => ψ a (t,x)))
    (hU : ∀ a, (Variables.ofFields (p a) (ψ a)).Sobolev (timeMeasure T))
    (hN : ∀ a, (⨆ t : Icc 0 T, kineticL2 (p a) (ψ a) t) ≠ ⊤)
    (hL : ∀ a, localEnergy (timeMeasure T) (Variables.ofFields (p a) (ψ a)).size ≠ ⊤) :
    (⨆ t : Icc 0 T, familyKineticL2 p ψ t) ≠ ⊤ ∧
      localEnergy (timeMeasure T) (componentNorm fun a => (Variables.ofFields (p a) (ψ a)).size) ≠ ⊤ := by
  let N (a : A) := ⨆ t : Icc 0 T, kineticL2 (p a) (ψ a) t
  have hNb : (⨆ t : Icc 0 T, familyKineticL2 p ψ t)^2 ≤ ∑ a, (N a)^2 := by
    rw [supremum_square]
    apply iSup_le
    intro t
    rw [familyKineticL2_sq_of_spatialSlices (fun a => hp a t t.property) (fun a => hψ a t t.property)]
    exact Finset.sum_le_sum fun a _ => ENNReal.pow_le_pow_left (le_iSup
      (fun r : Icc 0 T => kineticL2 (p a) (ψ a) r) t)
  have hNf : (∑ a, (N a)^2) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => ENNReal.pow_ne_top (hN a)
  let τ := timeMeasure T
  let u (a : A) := (Variables.ofFields (p a) (ψ a)).size
  have hLb : (localEnergy τ (componentNorm u))^2 ≤ ∑ a, (localEnergy τ (u a))^2 := by
    change (⨆ j : ℤ, (weight j)⁻¹*shellL2 τ (componentNorm u) j)^2 ≤ _
    rw [supremum_square]
    apply iSup_le
    intro j
    have he : (shellL2 τ (componentNorm u) j)^2 = ∑ a, (shellL2 τ (u a) j)^2 :=
      componentNorm_l2_sq _ u fun a => (hU a).size_meas.restrict
    rw [mul_pow,he,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← mul_pow]
    exact ENNReal.pow_le_pow_left (le_iSup (fun k : ℤ => (weight k)⁻¹*shellL2 τ (u a) k) j)
  have hLf : (∑ a, (localEnergy τ (u a))^2) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ =>
    ENNReal.pow_ne_top (hL a)
  exact ⟨((ENNReal.pow_ne_top_iff.mp (ne_top_of_le_ne_top hNf hNb)).resolve_right (by decide)),
    ((ENNReal.pow_ne_top_iff.mp (ne_top_of_le_ne_top hLf hLb)).resolve_right (by decide))⟩

end ChaplyginBlowup.Acoustic
