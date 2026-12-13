import ChaplyginBlowup.CorrectedTransportFixedNorm
import ChaplyginBlowup.CorrectedTransportPhysicalNorm
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! The quantitative Hilbert time-trace estimate of the exact corrected
velocity on the actual flow, for every fixed order in the base induction. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 8000000 in
theorem fixedCorrectedFlowTrace_physicalSize {T c₀ c₁ B G : ℝ} {m : ℕ}
    (hT : 0 < T) (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (ρ γ : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hρ : ∀ᵐ y ∂slabVolume T, c₀ ≤ ρ y ∧ ρ y ≤ c₁)
    (z F : List Space → SpaceTime → Space) (Z J : List Space → spaceFirstL2 T)
    (W : List Space → Trace T SpatialL2) :
    let μ := slabMassMeasure T ρ
    let S := slabSpatialSlices T
    (∀ (k : Fin 3) (I : List (Fin 3)), I ≠ [] → I.length ≤ m →
      let a := orderedDerivative (spacetimeSpatialWord (I.map axis)) (fun y => v y k)
      MemLp a ∞ μ ∧ ∀ᵐ y ∂μ, ‖a y‖ ≤ B) →
    MemLp (fun y => γ y/2) ∞ μ → (∀ᵐ y ∂μ, ‖γ y/2‖ ≤ G) →
    (∀ l : List Space, l.length ≤ m → MemLp (z l) 2 μ ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, S.symm (Z l) t x = z l (t,x)) →
    (∀ l : List Space, l.length ≤ m → MemLp (F l) 2 μ ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, S.symm (J l) t x = F l (t,x)) →
    (∀ l : List Space, l.length ≤ m → ‖W l‖ ≤ (Real.sqrt c₀)⁻¹*
      (lpNorm (z l) 2 μ / Real.sqrt T+Real.sqrt T*
        lpNorm (fun y => correctedTransportWord v z F l y+(γ y/2) • z l y) 2 μ)) →
    let L := Real.sqrt c₁*labelTimeSobolevNorm Z m
    let D := Real.sqrt c₁*labelTimeSobolevNorm J m
    ‖spatialSobolevTraceSize W m‖ ≤ (2:ℝ)^m*(Real.sqrt c₀)⁻¹*
      (L/Real.sqrt T+Real.sqrt T*(D+(3*(2:ℝ)^m*B+G)*L)) := by
  intro μ S hCoeff hγ hγB hz hF hWord L D
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) (labelTimeSobolevNorm_nonneg _ _)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (labelTimeSobolevNorm_nonneg _ _)
  let K := (Real.sqrt c₀)⁻¹*(L/Real.sqrt T+Real.sqrt T*(D+(3*(2:ℝ)^m*B+G)*L))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hμ := slabVolume_le_massMeasure hc₀ (hρ.mono fun _ hy => hy.1)
  have hMass (p : List Space → SpaceTime → Space) (P : List Space → spaceFirstL2 T)
      (hp : ∀ l : List Space, l.length ≤ m → MemLp (p l) 2 μ ∧
        ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, S.symm (P l) t x = p l (t,x))
      (i : List (Fin 3)) (hi : i.length ≤ m) :
      MemLp (p (i.map axis)) 2 μ ∧
        lpNorm (p (i.map axis)) 2 μ ≤ Real.sqrt c₁*labelTimeSobolevNorm P m := by
    obtain ⟨hm,hr⟩ := hp (i.map axis) (by simpa only [List.length_map] using hi)
    have hv : MemLp (p (i.map axis)) 2 ((timeMeasure T).prod (volume : Measure Space)) := by
      rw [← slabVolume_eq_prod]
      exact (hm.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ
    refine ⟨hm,(lpNorm_slabMass_le_of_time_representative hc₁ (hρ.mono fun _ hy => hy.2) _ hv _ hr).trans ?_⟩
    rw [S.symm.norm_map]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa only [List.ofFn_get] using
      (norm_weakWord_le_maximum P i.get).trans (spatialWordMaximum_le_labelTimeSobolevNorm P hi)
  refine (spatialSobolevTraceSize_le_of_wordBounds _ _ hK ?_).trans_eq (by dsimp only [K]; ring)
  intro j hj i
  let w := List.ofFn i
  have hw : w.length ≤ m := by simpa only [w,List.length_ofFn] using hj
  have hc := correctedTransportWord_fixedOrder_norm (μ := μ) hB hG hL v γ z F
    hCoeff hγ hγB (hMass z Z hz) (hMass F J hF) w hw
  refine (hWord (w.map axis) (by simpa only [List.length_map] using hw)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  exact add_le_add (div_le_div_of_nonneg_right (hMass z Z hz w hw).2 (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hc.2 (Real.sqrt_nonneg _))

end ChaplyginBlowup.Acoustic
