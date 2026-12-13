import ChaplyginBlowup.SoundProfileFrameSpatialForcing
import ChaplyginBlowup.NormalizedTransverseSpatialForceWeight
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! Identify the force in the existing closed transverse trajectory and
estimate that force using its actual unprojected spatial expression. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5000000 in
theorem closedProfile_gramForce_mixedWeight_of_sameTrace
    {T ℓ w R a r p : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hr : 0 ≤ r)
    {s : ℝ≥0∞} (hs : 1 ≤ s) {O : Set Space} (hO : IsOpen O)
    (hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (X v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ) (G : SoundProfile)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (f W : Space × ℝ → Trace T E)
    (t : Icc (0:ℝ) T) (k : ℕ) (q : ℝ) (C H : ℕ → ℝ) :
    let I := Icc (0:ℝ) T
    let L := O ×ˢ (univ : Set ℝ)
    let S := I ×ˢ L
    let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
    let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
    let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G ((z.1,X (z.1,z.2.1)),z.2.2)
    let A (x : Space × ℝ) (s : I) := -(2:ℝ) • (P (s,x)).comp (Q₁ x.1 s)
    let fj (y : Space × ℝ) := iteratedDerivWithin k (fun u => traceExtension hT.le (f y) u) I t
    let ν := transverseWeightedLabelAngleMeasure ℓ w R
    ContDiffOn ℝ ∞ P S → ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set (Space × ℝ))) →
    (∀ x ∈ L, ∀ s : I,
      HasDerivWithinAt (traceExtension hT.le (W x)) (A x s (W x s)+f x s) I (s:ℝ)) →
    (∀ x ∈ L, ∀ s : I,
      HasDerivWithinAt (traceExtension hT.le (W x)) (A x s (W x s)-P (s,x) (F (s,x))) I (s:ℝ)) →
    (∀ j ≤ k, 0 ≤ C j) → (∀ j ≤ k, 0 ≤ H j) →
    (∀ j ≤ k, ∀ m (x : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T P j t) x.val m‖ ≤ C j*weight m a r) →
    (∀ j ≤ k, ∀ m,
      let Jet (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet transverseLabelAngleAxis q F j t m x.val
      MemLp Jet s ν ∧ lpNorm Jet s ν ≤ H j*weight m a r) →
    (∀ x ∈ L, ∀ s : I, f x s = -P (s,x) (F (s,x))) ∧
    ∀ m, let Jet (x : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis fj x.val m
      MemLp Jet s ν ∧ lpNorm Jet s ν ≤
        (∑ j ∈ range (k+1), (k.choose j:ℝ)*(3*C j*H (k-j)))*weight m a r := by
  intro I L S Qf P F A fj ν hP hF hDriven hPhysical hC hH hCoeff hBudget
  have hRead (x : Space × ℝ) (hx : x ∈ L) (s : I) : f x s = -P (s,x) (F (s,x)) := by
    apply add_left_cancel (a := A x s (W x s))
    have hUnique := uniqueDiffOn_Icc hT s s.property
    simpa only [sub_eq_add_neg] using
      ((hDriven x hx s).derivWithin hUnique).symm.trans ((hPhysical x hx s).derivWithin hUnique)
  refine ⟨hRead, ?_⟩
  let N : Space →L[ℝ] Space := -(ContinuousLinearMap.id ℝ Space)
  let Fneg (z : ℝ × (Space × ℝ)) := -F z
  have hFneg : ContDiffOn ℝ ∞ Fneg (I ×ˢ (univ : Set (Space × ℝ))) := hF.neg
  have hReadNeg (x : Space × ℝ) (hx : x ∈ L) (s : I) : f x s = P (s,x) (Fneg (s,x)) := by
    rw [hRead x hx s, show Fneg (s,x) = -F (s,x) by rfl, map_neg]
  have hBudgetNeg (j : ℕ) (hj : j ≤ k) (m : ℕ) :
      let Jet (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet transverseLabelAngleAxis q Fneg j t m x.val
      MemLp Jet s ν ∧ lpNorm Jet s ν ≤ H j*weight m a r := by
    intro Jet
    have hSl : profileSlabTimeSlice T Fneg j t = N ∘ profileSlabTimeSlice T F j t :=
      profileSlabTimeSlice_map hT N hF j t
    have hNeg : Jet = fun x : transverseLabelAngleRegion ℓ =>
        -profileSlabTimeWordJet transverseLabelAngleAxis q F j t m x.val := by
      funext x
      have hJet : orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T Fneg j t) x.val m =
          -orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) x.val m := by
        rw [hSl]
        apply PiLp.ext
        intro v
        exact orderedDerivative_map isOpen_univ _ N
          (profileSlabTimeSlice_contDiff hT hF j t).contDiffOn (mem_univ _)
      change q • orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T Fneg j t) x.val m = _
      rw [hJet, smul_neg]
    rw [hNeg]
    let V (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet transverseLabelAngleAxis q F j t m x.val
    obtain ⟨hMem,hCap⟩ := hBudget j hj m
    change MemLp (-V) s ν ∧ lpNorm (-V) s ν ≤ H j*weight m a r
    exact ⟨hMem.neg, (lpNorm_neg V s ν).le.trans hCap⟩
  have hFLocal : ContDiffOn ℝ ∞ Fneg S := hFneg.mono (Set.prod_mono Subset.rfl (subset_univ _))
  exact normalizedTransverse_force_mixedWeight_le_of_spatialSource hT ha hr hs hO hRegion Q f Fneg t k q C H
    hP hFLocal hReadNeg hC hH hCoeff hBudgetNeg

end ChaplyginBlowup.Acoustic
