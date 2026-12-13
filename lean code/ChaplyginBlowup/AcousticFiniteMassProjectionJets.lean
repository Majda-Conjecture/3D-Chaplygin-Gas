import ChaplyginBlowup.AcousticFinitePressureProjection
import ChaplyginBlowup.AcousticFiniteTimeMassProjection
import ChaplyginBlowup.AcousticPressureWordBound

/-! Bounded finite spatial jets of the same physical pressure projection
for every raw time L² input. -/

noncomputable section

open Finset Filter MeasureTheory
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

/-- The original mass projection equation on time slices. -/
abbrev IsTimeMassGradientProjection {T : ℝ} (ρ : ℝ → Space → ℝ)
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2) : Prop :=
  ∀ f : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T,
    let W := gradientSpace (volume : Measure Space)
    let A := spatialCoefficientL2 (densityOperator_memLp (hρ t))
    Q f t ∈ W ∧ W.starProjection (A (Q f t)) = W.starProjection (A (f t))

/-- The derivative estimate through a fixed order for the actual projection. -/
def finiteMassProjectionWordFactor (m : ℕ) (κ B : ℝ) : ℝ :=
  1 + (max 2 ((2:ℝ)^m*B/κ))^(1+2*m)*((κ+B)/κ)

/-- The jet of the same projected field, together with the differentiated
mass equation and a bound in terms of the actual raw source words. -/
abbrev HasFiniteMassGradientProjectionControl {T : ℝ} (m : ℕ) (κ : ℝ)
    {ρ : ℝ → Space → ℝ}
    (hD : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T))
    (Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2) (C : ℝ) : Prop :=
  ∀ q : List Space → spaceFirstL2 T, HasSpatialWeakDerivativesTo m q →
    ∃ U : List Space → spaceFirstL2 T,
      U [] = slabSpatialSlices T (Q ((slabSpatialSlices T).symm (q []))) ∧
      HasSpatialWeakDerivativesTo m U ∧
      (∀ l : List Space, l.length ≤ m →
        let B := piolaSlabMultiplierTo m hD
        let F := B [] (q l)+spatialWeakCommutator B (q-U) l
        (κ*‖U l‖ ≤ ‖(pressureGradientSlab T).starProjection F‖) ∧
        U l ∈ pressureGradientSlab T ∧
          (pressureGradientSlab T).starProjection (B [] (U l)) =
            (pressureGradientSlab T).starProjection F) ∧
      ∀ {M : ℝ}, 0 ≤ M → (∀ j ≤ m, spatialWordMaximum q j ≤ M) →
        ∀ j ≤ m, spatialWordMaximum U j ≤ C*M

private theorem norm_finiteSlabMultiplier_le {T C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    {D : List Space → SpaceTime → Space →L[ℝ] Space}
    (hD : ∀ l : List Space, l.length ≤ m → MemLp (D l) ∞ (labelSlabMeasure T))
    {l : List Space} (hl : l.length ≤ m) (hBound : ∀ᵐ z ∂labelSlabMeasure T, ‖D l z‖ ≤ C) :
    ‖piolaSlabMultiplierTo m hD l‖ ≤ C := by
  rw [piolaSlabMultiplierTo,dif_pos hl]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  obtain ⟨w,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
  simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
  exact (boundedL2Multiplier (hD l hl)).le_of_opNorm_le (boundedL2Multiplier_norm_le (hD l hl) hC hBound) w

set_option maxHeartbeats 14000000 in
/-- From finite density coefficients, realize a single mass-gradient
operator on all inputs, with exact differentiated equations through `m`. -/
theorem exists_acousticFinite_timeMassProjection_jets {T κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (m : ℕ) (ρ : ℝ → Space → ℝ)
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x) :
    let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    ∀ (hD : ∀ l : List Space, l.length ≤ m → MemLp (D l) ∞ (labelSlabMeasure T)),
      (∀ l : List Space, l.length ≤ m → StronglyMeasurable (D l)) →
      (∀ l : List Space, l.length < m → ∃ C : ℝ≥0, ∀ᵐ t ∂timeMeasure T,
        LipschitzWith C (fun x : Space => D l (t,x))) →
      (∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ z ∂labelSlabMeasure T, ‖D (w.map axis) z‖ ≤ B) →
      ∃ Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2,
        ‖Q‖ ≤ κ⁻¹*B ∧ IsTimeMassGradientProjection ρ hρ Q ∧
        HasFiniteMassGradientProjectionControl m κ hD Q (finiteMassProjectionWordFactor m κ B) := by
  intro D hD hMeas hLip hCap
  let Bop := piolaSlabMultiplierTo m hD
  have hD₀ : MemLp (fun z : SpaceTime => densityOperator (ρ z.1) z.2) ∞ (labelSlabMeasure T) :=
    hD [] (Nat.zero_le m)
  have hMul₀ : ‖boundedL2Multiplier hD₀‖ ≤ B :=
    boundedL2Multiplier_norm_le hD₀ hB (hCap [] (Nat.zero_le m))
  obtain ⟨Q,hQ,hProj⟩ := exists_acousticFinite_timeMassProjection hκ ρ hρ hD₀ hPos
  refine ⟨Q,hQ.trans (mul_le_mul_of_nonneg_left hMul₀ (inv_nonneg.mpr hκ.le)),hProj,?_⟩
  intro q hq
  let L := slabSpatialSlices T
  obtain ⟨U,hU₀,hU,hEq⟩ := exists_physicalProjectedGradient_finite_slabJets m hκ hρ hPos q hq
    (Q (L.symm (q []))) (hProj (L.symm (q []))) hD hMeas hLip
  refine ⟨U,hU₀,hU,fun l hl => ⟨(hEq l hl).1,(hEq l hl).2.1,(hEq l hl).2.2.1⟩,?_⟩
  intro M hM hRaw j hj
  have hBop (w : List (Fin 3)) (hw : w.length ≤ m) : ‖Bop (w.map axis)‖ ≤ B :=
    norm_finiteSlabMultiplier_le hB hD (by simpa only [List.length_map] using hw) (hCap w hw)
  have hR := pressureRemainder_wordBound_of_densityEquation hκ m Bop q U
    (fun l hl => (hEq l hl).1.trans (Submodule.norm_starProjection_apply_le _ _))
      hB hB hM (hBop [] (Nat.zero_le m)) (fun w _ hw => hBop w hw) hRaw j hj
  apply Finset.sup'_le
  intro i _
  let l := (List.ofFn i).map axis
  have hqWord : ‖q l‖ ≤ M := (norm_weakWord_le_maximum q i).trans (hRaw j hj)
  have hRem := (norm_weakWord_le_maximum (q-U) i).trans hR
  change ‖U l‖ ≤ _
  calc
    _ = ‖q l-(q-U) l‖ := by rw [Pi.sub_apply,sub_sub_cancel]
    _ ≤ ‖q l‖+‖(q-U) l‖ := norm_sub_le _ _
    _ ≤ M+(max 2 ((2:ℝ)^m*B/κ))^(1+2*m)*((κ+B)*M/κ) := add_le_add hqWord hRem
    _ = _ := by unfold finiteMassProjectionWordFactor; ring

end ChaplyginBlowup.Acoustic
