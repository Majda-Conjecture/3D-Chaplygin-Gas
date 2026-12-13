import ChaplyginBlowup.AcousticFiniteMassProjectionJets
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.SlabSpatialWeakDerivative

/-! Uniqueness and differences of the actual finite mass projection. -/

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 6500000 in
/-- Any gradient satisfying the same mass equation is exactly the output
of the constructed projection. -/
theorem IsTimeMassGradientProjection.eq_of_sliceEquation {T κ : ℝ} (hκ : 0 < κ)
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2} (hQ : IsTimeMassGradientProjection ρ hρ Q)
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    {f Y : TimeL2 T SpatialL2}
    (hY : ∀ᵐ t ∂timeMeasure T,
      let W := gradientSpace (volume : Measure Space)
      let A := spatialCoefficientL2 (densityOperator_memLp (hρ t))
      Y t ∈ W ∧ W.starProjection (A (Y t)) = W.starProjection (A (f t))) :
    Q f = Y := by
  apply Lp.ext
  filter_upwards [hPos,hQ f,hY] with t ht hEq hYt
  obtain ⟨V,_,_,_,_,hUnique⟩ := exists_unweightedMassGradientEquation (hρ t) hκ ht (f t)
  exact (hUnique _ hEq.1 hEq.2).trans (hUnique _ hYt.1 hYt.2).symm

set_option maxHeartbeats 9500000 in
/-- The word bound applies directly to differences of any two derivative
families of the same linear mass projection. -/
theorem HasFiniteMassGradientProjectionControl.difference_word_bound {T κ C : ℝ} {m : ℕ}
    {ρ : ℝ → Space → ℝ}
    {hD : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2}
    (hProjection : HasFiniteMassGradientProjectionControl m κ hD Q C)
    {f g U V : List Space → spaceFirstL2 T}
    (hf : HasSpatialWeakDerivativesTo m f) (hg : HasSpatialWeakDerivativesTo m g)
    (hU : HasSpatialWeakDerivativesTo m U) (hV : HasSpatialWeakDerivativesTo m V)
    (hU₀ : U [] = slabSpatialSlices T (Q ((slabSpatialSlices T).symm (f []))))
    (hV₀ : V [] = slabSpatialSlices T (Q ((slabSpatialSlices T).symm (g []))))
    {M : ℝ} (hM : 0 ≤ M) (hSource : ∀ j ≤ m, spatialWordMaximum (f-g) j ≤ M)
    (j : ℕ) (hj : j ≤ m) :
    spatialWordMaximum (U-V) j ≤ C*M := by
  have hfg : HasSpatialWeakDerivativesTo m (f-g) := fun l e hl => (hf l e hl).sub (hg l e hl)
  have hUV : HasSpatialWeakDerivativesTo m (U-V) := fun l e hl => (hU l e hl).sub (hV l e hl)
  obtain ⟨W,hW₀,hW,_,hBound⟩ := hProjection (f-g) hfg
  have hBase : (U-V) [] = W [] := by
    rw [hW₀,Pi.sub_apply,Pi.sub_apply,hU₀,hV₀,map_sub,map_sub,map_sub]
  apply Finset.sup'_le
  intro i _
  let l := (List.ofFn i).map axis
  have hl : l.length ≤ m := by simpa only [l,List.length_map,List.length_ofFn] using hj
  change ‖(U-V) l‖ ≤ _
  rw [hUV.eq_of_base hW hBase _ hl hl]
  exact (norm_weakWord_le_maximum W i).trans (hBound hM hSource j hj)

set_option maxHeartbeats 9500000 in
/-- Read the projection's finite jets in the time L² realization of the
original acoustic source. -/
theorem HasFiniteMassGradientProjectionControl.exists_timeL2_jets {T κ C : ℝ} {m : ℕ}
    {ρ : ℝ → Space → ℝ}
    {hD : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2}
    (hProjection : HasFiniteMassGradientProjectionControl m κ hD Q C)
    (f : List Space → TimeL2 T SpatialL2) (hf : HasTimeL2SpatialWeakDerivativesTo m f) :
    ∃ U : List Space → TimeL2 T SpatialL2, U [] = Q (f []) ∧
      HasTimeL2SpatialWeakDerivativesTo m U ∧
      ∀ {M : ℝ}, 0 ≤ M →
        (∀ w : List (Fin 3), w.length ≤ m → ‖f (w.map axis)‖ ≤ M) →
        ∀ w : List (Fin 3), w.length ≤ m → ‖U (w.map axis)‖ ≤ C*M := by
  let L := slabSpatialSlices T
  let q (l : List Space) := L (f l)
  have hq : HasSpatialWeakDerivativesTo m q :=
    fun l e hl => isSpatialWeakDerivative_slabSpatialSlices (hf l e hl)
  obtain ⟨V,hV₀,hV,_,hBound⟩ := hProjection q hq
  let U (l : List Space) := L.symm (V l)
  refine ⟨U,?_,?_,?_⟩
  · change L.symm (V []) = Q (f [])
    rw [hV₀]
    change L.symm (L (Q (L.symm (L (f []))))) = Q (f [])
    simp only [L.symm_apply_apply]
  · intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [U,L,LinearIsometryEquiv.apply_symm_apply] using hV l e hl
  · intro M hM hRaw w hw
    have hRaw' (j : ℕ) (hj : j ≤ m) : spatialWordMaximum q j ≤ M := by
      apply Finset.sup'_le
      intro i _
      change ‖L (f ((List.ofFn i).map axis))‖ ≤ M
      rw [L.norm_map]
      exact hRaw _ (by simpa only [List.length_ofFn] using hj)
    have hWord := norm_weakWord_le_maximum V w.get
    rw [List.ofFn_get] at hWord
    rw [show U (w.map axis) = L.symm (V (w.map axis)) from rfl,L.symm.norm_map]
    exact hWord.trans (hBound hM hRaw' _ hw)

end ChaplyginBlowup.Acoustic
