import ChaplyginBlowup.FiniteFlowDisplacementDuhamel
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.CoordinateJetNorm

/-! The required velocity jets come from the paper's finite physical
background norm, including the uniform bounds on strictly lower jets. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

theorem exists_uniform_iteratedFDeriv_bounds_of_slab_trace
    {T : ℝ} (k : ℕ) {v : SpaceTime → Space}
    (hV : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hVb : HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => v (t,x))) :
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ i ≤ k, ∀ (t : Icc (0:ℝ) T) x,
      ‖iteratedFDeriv ℝ i (fun y => v (t,y)) x‖ ≤ B i := by
  classical
  let I := Icc (0:ℝ) T
  have hBound (l : List Space) (hl : l.length ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : I, ∀ x, ‖orderedDerivative l (fun y => v (t,y)) x‖ ≤ C := by
    obtain ⟨G,hG,hRep⟩ := hVb l hl
    obtain ⟨M,hM⟩ := (isCompact_range hG.norm).bddAbove
    refine ⟨max 0 M,le_max_left _ _,fun t x => ?_⟩
    rw [← hRep t x]
    exact ((G t).norm_coe_le_norm x).trans ((hM (mem_range_self t)).trans (le_max_right _ _))
  choose C hC hNorm using hBound
  let B (i : ℕ) := if hi : i ≤ k then ∑ w : Fin i → Fin 3,
    C ((List.ofFn w).map axis) (by simpa only [List.length_map,List.length_ofFn] using hi) else 0
  refine ⟨B,?_,?_⟩
  · intro i
    unfold B
    split
    · exact sum_nonneg fun w _ => hC _ _
    · exact le_rfl
  · intro i hi t x
    refine (norm_iteratedFDeriv_le_sum_coordinateJets (hV t) i x).trans ?_
    rw [show B i = ∑ w : Fin i → Fin 3,
      C ((List.ofFn w).map axis) (by simpa only [List.length_map,List.length_ofFn] using hi) from dif_pos hi]
    exact sum_le_sum fun w _ => hNorm _ _ t x

theorem completeFlow_finiteVelocitySobolevInput_of_background
    {T : ℝ} (hT : 0 < T) {V : Set SpaceTime} {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v V)
    (hPhysical : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ V)
    (m : ℕ) {c γ : SpaceTime → ℝ}
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hG₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, ∀ᵐ x ∂(volume : Measure Space), Γ [] t x = γ (t,x))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x))) :
    let I := Icc (0:ℝ) T
    let N := (3:ℝ)^(m+1)*weightedInverseBackgroundSobolevNorm m G Γ E
    let D (u : ℝ) := ∑ k : Fin (m+1), lpNorm
      (iteratedFDeriv ℝ (k.val+1) (fun x => v (u,x))) 2 volume
    (∀ j ≤ m+1, ∀ t : I, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x)))
      2 (volume : Measure Space) ∧ lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ N) ∧
    (∫ u in I, D u) ≤ T*((m+1:ℕ):ℝ)*N ∧
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ i ≤ m, ∀ (t : I) x,
      ‖iteratedFDeriv ℝ i (fun y => v (t,y)) x‖ ≤ B i := by
  intro I N D
  let S := I ×ˢ (univ : Set Space)
  have hVs (t : I) : ContDiff ℝ ∞ (fun x => v (t,x)) := contDiffOn_univ.mp
    (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => hPhysical ⟨t.property,mem_univ x⟩))
  have background := pressureBackground_derivative_norms_of_SobolevTrace m G Γ E
    hG hΓ hG₀ hΓ₀ hVs hc hγ
  have hDerivative (j : ℕ) (hj : j ≤ m+1) (t : I) :
      MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ N :=
    (background.2 t).1 j hj
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hCont (j : ℕ) : ContinuousOn (fun z : SpaceTime =>
      iteratedFDeriv ℝ j (fun x => v (z.1,x)) z.2) S :=
    (contDiffOn_spatialSliceJets_of_closedSlab hT (hv.mono hPhysical) j).continuousOn
  have hInt : IntegrableOn D I := integrable_finsetSum (Finset.univ : Finset (Fin (m+1)))
    fun j _ => integrable_lpNorm_slice (memLp_of_uniform_spatial_slices_on_slab
      volume (hCont (j.val+1)) (hDerivative (j.val+1) j.isLt))
  have hBound (u : I) : D u ≤ ((m+1:ℕ):ℝ)*N := calc
    _ ≤ ∑ _j : Fin (m+1), N := sum_le_sum fun j _ => (hDerivative (j.val+1) j.isLt u).2
    _ = _ := by simp
  have hTime : (∫ u in I, D u) ≤ T*((m+1:ℕ):ℝ)*N := calc
    _ ≤ ∫ _ in I, ((m+1:ℕ):ℝ)*N := setIntegral_mono_on hInt
      (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc (fun u hu => hBound ⟨u,hu⟩)
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le),sub_zero,mul_assoc]
  let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hVs t))
  have hWords : HasContinuousBoundedSpatialDerivativesTo m f :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G f hf hG hG₀
  have hVWords : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => v (t,x)) :=
    hWords.map (WithLp.sndL 2 ℝ ℝ Space) hf
  exact ⟨hDerivative,hTime,exists_uniform_iteratedFDeriv_bounds_of_slab_trace m hVs hVWords⟩

end ChaplyginBlowup.Acoustic
