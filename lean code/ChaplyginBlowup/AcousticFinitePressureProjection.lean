import ChaplyginBlowup.SlabMassGradientRegularity
import ChaplyginBlowup.PiolaCommutatorTimeSlices

/-! Finite-order regularity of the original mass-projected pressure gradient.
Coefficient families are extended by zero only beyond the estimated order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace ChaplyginBlowup.Acoustic
open Helmholtz TimeSobolev Variational

/-- The closed subspace of slab fields whose spatial slices are gradients. -/
def pressureGradientSlab (T : ℝ) : Submodule ℝ (spaceFirstL2 T) :=
  ((1-(timeSubspace (gradientSpace (volume : Measure Space)) T).starProjection).comp
    (slabSpatialSlices T).symm.toLinearIsometry.toContinuousLinearMap).ker

instance (T : ℝ) : CompleteSpace (pressureGradientSlab T) :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

set_option maxHeartbeats 15200000 in
/-- Recover the derivatives of the same projected gradient from only
finite coefficient data and the original weak projection equation. -/
theorem exists_physicalProjectedGradient_finite_slabJets {T κ : ℝ} (n : ℕ) (hκ : 0 < κ)
    {ρ : ℝ → Space → ℝ}
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (q : List Space → spaceFirstL2 T) (hq : HasSpatialWeakDerivativesTo n q)
    (Y : TimeL2 T SpatialL2)
    (hEq : ∀ᵐ t ∂timeMeasure T,
      let W := gradientSpace (volume : Measure Space)
      let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
      Y t ∈ W ∧ W.starProjection (M (Y t)) =
        W.starProjection (M ((slabSpatialSlices T).symm (q []) t))) :
    let A (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∀ hA : ∀ l : List Space, l.length ≤ n → MemLp (A l) ∞ (labelSlabMeasure T),
      (∀ l : List Space, l.length ≤ n → StronglyMeasurable (A l)) →
      (∀ l : List Space, l.length < n → ∃ C : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun x : Space => A l (t,x))) →
      ∃ U : List Space → spaceFirstL2 T, U [] = slabSpatialSlices T Y ∧ HasSpatialWeakDerivativesTo n U ∧
        ∀ l : List Space, l.length ≤ n →
          let B := piolaSlabMultiplierTo n hA
          let G := B [] (q l)+spatialWeakCommutator B (fun k => q k-U k) l
          (κ*‖U l‖ ≤ ‖(pressureGradientSlab T).starProjection G‖) ∧
          U l ∈ pressureGradientSlab T ∧
          (pressureGradientSlab T).starProjection (B [] (U l)) =
            (pressureGradientSlab T).starProjection G ∧
          ∀ᵐ t ∂timeMeasure T,
            let W := gradientSpace (volume : Measure Space)
            let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
            W.starProjection (M ((slabSpatialSlices T).symm (U l) t)) =
              W.starProjection ((slabSpatialSlices T).symm G t) := by
  intro A hA hAM hLip
  let B := piolaSlabMultiplierTo n hA
  let L := slabSpatialSlices T
  let E := slabL2Slices T
  have hB₀ (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, L.symm (B [] (L u)) t =
        spatialCoefficientL2 (densityOperator_memLp (hρ t)) (u t) := by
    let f := E.symm u
    have hf : E f = u := E.apply_symm_apply _
    let z := boundedL2Multiplier (hA [] (Nat.zero_le n)) f
    have hAct : B [] (L u) = L (E z) := by
      rw [← hf]
      change spaceFirstSlabMultiplier (hA [] (Nat.zero_le n)) (L (E f)) = L (E z)
      exact spaceFirstSlabMultiplier_apply (hA [] (Nat.zero_le n)) f
    rw [hAct,L.symm_apply_apply]
    have hSlice : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E z t x = densityOperator (ρ t) x (u t x) := by
      have hv := slabL2Slices_ae f
      rw [hf] at hv
      filter_upwards [slabL2Slices_ae z,Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae (hA [] (Nat.zero_le n)) f),hv]
        with t h₁ h₂ h₃
      filter_upwards [h₁,h₂,h₃] with x h₁ h₂ h₃
      change E z t x = z (t,x) at h₁
      change z (t,x) = densityOperator (ρ t) x (f (t,x)) at h₂
      exact h₁.trans (h₂.trans (congrArg (densityOperator (ρ t) x) h₃.symm))
    filter_upwards [hSlice] with t ht
    apply Lp.ext
    filter_upwards [ht,spatialCoefficientL2_ae (densityOperator_memLp (hρ t)) (u t)] with x hx hy
    exact hx.trans hy.symm
  have hB (l : List Space) (hl : l.length < n) (e : Space) :
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ h ∈ Ioc (0:ℝ) 1, ∀ u : spaceFirstL2 T,
          ‖spatialDifferenceCommutator e h (B l) u‖ ≤ C*‖u‖) ∧
        ∀ u : spaceFirstL2 T, Tendsto (fun j => spatialDifferenceCommutator e (differenceStep j) (B l) u)
          atTop (𝓝 (B (e::l) u)) := by
    have he : (e::l).length ≤ n := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    obtain ⟨C,hC⟩ := hLip l hl
    have hRep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        A (e::l) (t,a) = fderiv ℝ (fun x : Space => A l (t,x)) a e :=
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
    obtain ⟨hA',hLim⟩ := slabLipschitzCoefficient_commutator_bounds
      (hA l hl.le) (hAM l hl.le) (hAM (e::l) he) hC e hRep
    refine ⟨(C:ℝ)*‖e‖,mul_nonneg C.coe_nonneg (norm_nonneg _),?_,?_⟩
    · intro h hh u
      simpa only [B,piolaSlabMultiplierTo,dif_pos hl.le] using (hLim u).1 h hh
    · intro u
      simpa only [B,piolaSlabMultiplierTo,dif_pos hl.le,dif_pos he] using (hLim u).2
  exact exists_slabMassGradient_spatialJets n hκ ρ hρ hPos B hB₀ hB q hq Y hEq


end ChaplyginBlowup.Acoustic
