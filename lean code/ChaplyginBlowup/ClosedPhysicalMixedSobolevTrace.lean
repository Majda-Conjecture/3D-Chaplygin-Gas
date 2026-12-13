import ChaplyginBlowup.ClosedPhysicalL2TimeTrace
import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.ProfileMixedJetBudget
import ChaplyginBlowup.OrderedWordCommutatorIdentity
import ChaplyginBlowup.SmoothSpatialWeakJets
import ChaplyginBlowup.SpatialWeakCommutator

/-! The actual coordinate jets give the genuine Sobolev traces of the
original field and of its first closed time derivative. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
set_option maxHeartbeats 6200000 in
theorem memLp_and_lpNorm_orderedDerivative_le_of_coordinateJet
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (w : List Space)
    (hJ : MemLp (fun x => orderedWordJet axis f x w.length) 2 volume) :
    MemLp (orderedDerivative w f) 2 volume ∧
      lpNorm (orderedDerivative w f) 2 volume ≤
        ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Space) E w.get‖ *
          ((3:ℝ)^w.length * lpNorm (fun x => orderedWordJet axis f x w.length) 2 volume) := by
  let n := w.length
  let J (x : Space) := orderedWordJet axis f x n
  let P := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Space) E w.get
  have hDir : orderedDerivative w f = P ∘ iteratedFDeriv ℝ n f := by
    funext x
    have h := iteratedFDeriv_apply_directionWord n w.get hf x
    rw [List.ofFn_get] at h
    exact h.symm
  have hCoord (v : Fin n → Fin 3) :
      MemLp (orderedDerivative ((List.ofFn v).map axis) f) 2 volume ∧
        lpNorm (orderedDerivative ((List.ofFn v).map axis) f) 2 volume ≤ lpNorm J 2 volume := by
    let Q : FiniteL2Array (Fin n → Fin 3) E →L[ℝ] E := PiLp.proj 2 (fun _ : Fin n → Fin 3 => E) v
    have hEq : orderedDerivative ((List.ofFn v).map axis) f = Q ∘ J := by
      funext x
      change orderedDerivative ((List.ofFn v).map axis) f x = orderedDerivative (List.ofFn (axis ∘ v)) f x
      rw [List.map_ofFn]
    have hPt (x : Space) : ‖orderedDerivative ((List.ofFn v).map axis) f x‖ ≤ ‖J x‖ := by
      rw [hEq]
      exact PiLp.norm_apply_le (J x) v
    have hNorm := lpNorm_mono_real hJ.norm hPt
    rw [lpNorm_norm hJ.aestronglyMeasurable] at hNorm
    exact ⟨hEq.symm ▸ Q.comp_memLp' hJ,hNorm⟩
  obtain ⟨hMem,hNorm⟩ := iteratedFDeriv_memLp_of_coordinateWord n hf (fun v => (hCoord v).1)
  have hTensor : lpNorm (iteratedFDeriv ℝ n f) 2 volume ≤ (3:ℝ)^n*lpNorm J 2 volume := by
    apply hNorm.trans
    calc
      _ ≤ ∑ _v : Fin n → Fin 3, lpNorm J 2 volume := Finset.sum_le_sum fun v _ => (hCoord v).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hPt (x : Space) : ‖orderedDerivative w f x‖ ≤ ‖P‖*‖iteratedFDeriv ℝ n f x‖ := by
    rw [hDir]
    exact P.le_opNorm _
  have hNorm' := lpNorm_mono_real (hMem.norm.const_smul ‖P‖) hPt
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg P),lpNorm_norm hMem.1] at hNorm'
  exact ⟨hDir.symm ▸ P.comp_memLp' hMem,hNorm'.trans (mul_le_mul_of_nonneg_left hTensor (norm_nonneg P))⟩

set_option maxHeartbeats 11000000 in
theorem exists_closedPhysicalMixedSobolevTraces {T : ℝ} (hT : 0 < T) (g : SpaceTime → E)
    (hg : ContDiffOn ℝ ∞ g (Icc (0:ℝ) T ×ˢ (univ : Set Space))) (B : ℕ → ℕ → ℝ)
    (hB : ∀ j ≤ 2, ∀ l, 0 ≤ B j l)
    (hJet : ∀ j ≤ 2, ∀ (t : Icc (0:ℝ) T) l,
      let J (x : Space) := orderedWordJet axis (profileSlabTimeSlice T g j t) x l
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ B j l) :
    ∃ U V : List Space → Trace T (HilbertSpatialL2 E),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) ∧
      (∀ w (t : Icc (0:ℝ) T), (U w t : Space → E) =ᵐ[volume]
        orderedDerivative w (fun x => g (t,x))) ∧
      (∀ w (t : Icc (0:ℝ) T), (V w t : Space → E) =ᵐ[volume]
        orderedDerivative w (profileSlabTimeSlice T g 1 t)) ∧
      ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U w)) (V w t) (Icc 0 T) t := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let hI := uniqueDiffOn_Icc hT
  let hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  let J (j : ℕ) (z : SpaceTime) := iteratedDerivWithin j (fun r => g (r,z.2)) I z.1
  let v (w : List Space) := w.map fun e => ((0:ℝ),e)
  let F (w : List Space) (j : ℕ) := orderedDerivativeWithin S (v w) (J j)
  have hJ (j : ℕ) : ContDiffOn ℝ ∞ (J j) S := profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hg j
  have hF (w : List Space) (j : ℕ) : ContDiffOn ℝ ∞ (F w j) S := orderedDerivativeWithin_contDiffOn hS (hJ j) _
  have hRead (w : List Space) (j : ℕ) (t : I) (x : Space) :
      F w j (t,x) = orderedDerivative w (profileSlabTimeSlice T g j t) x :=
    orderedDerivativeWithin_spaceSlice hI (hJ j) t.property w x
  have hTime (u : SpaceTime → E) (hu : ContDiffOn ℝ ∞ u S) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => u (s,x)) (fderivWithin ℝ u S (t,x) (1,0)) I t := by
    have hPath : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (t:ℝ) I x)
    have hD := (hu.differentiableOn (by simp) (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
    have hMaps : MapsTo (fun s : ℝ => (s,x)) I S := fun _ hs => ⟨hs,mem_univ x⟩
    exact hD.comp_hasDerivWithinAt (t:ℝ) hPath hMaps
  have hBaseRate (j : ℕ) : EqOn (fun z => fderivWithin ℝ (J j) S z (1,0)) (J (j+1)) S := by
    rintro ⟨t,x⟩ ht
    change fderivWithin ℝ (J j) S (t,x) (1,0) = iteratedDerivWithin (j+1) (fun s => g (s,x)) I t
    rw [iteratedDerivWithin_succ]
    exact ((hTime (J j) (hJ j) ⟨t,ht.1⟩ x).derivWithin (hI t ht.1)).symm
  have hRate (w : List Space) (j : ℕ) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => F w j (s,x)) (F w (j+1) (t,x)) I t := by
    have ht : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ _⟩
    have he := orderedDerivativeWithin_slab_directional hT (v w) (1,0) (hJ j) ht
    have hc := orderedDerivativeWithin_congr_eqOn (hBaseRate j) (v w) ht
    exact (hTime (F w j) (hF w j) t x).congr_deriv (he.symm.trans hc)
  let L (w : List Space) := ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Space) E w.get‖ * (3:ℝ)^w.length
  have hBound (w : List Space) (j : ℕ) (hj : j ≤ 2) (t : I) :
      MemLp (fun x => F w j (t,x)) 2 volume ∧ lpNorm (fun x => F w j (t,x)) 2 volume ≤ L w * B j w.length := by
    obtain ⟨hMem,hNorm⟩ := memLp_and_lpNorm_orderedDerivative_le_of_coordinateJet
      (profileSlabTimeSlice_contDiff hT hg j t) w (hJet j hj t w.length).1
    rw [funext (hRead w j t)]
    refine ⟨hMem,hNorm.trans ?_⟩
    dsimp only [L]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJet j hj t w.length).2 (by positivity))
      (norm_nonneg (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => Space) E w.get))
  have hPair (w : List Space) := exists_closedPhysicalL2TimeTrace hT.le
    (B := L w*B 1 w.length) (C := L w*B 2 w.length)
    (mul_nonneg (by dsimp only [L]; positivity) (hB 1 (by decide) w.length))
    (mul_nonneg (by dsimp only [L]; positivity) (hB 2 le_rfl w.length))
    (F w 0) (F w 1) (F w 2) (hF w 1).continuousOn (hF w 2).continuousOn (hRate w 0) (hRate w 1)
    (fun t => (hBound w 0 (by decide) t).1) (hBound w 1 (by decide)) (hBound w 2 le_rfl)
  choose U V hU hV hUV using hPair
  have hZero (t : I) : profileSlabTimeSlice T g 0 t = fun x => g (t,x) := by
    funext x
    simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
  have hU₀ (w : List Space) (t : I) : (U w t : Space → E) =ᵐ[volume] orderedDerivative w (fun x => g (t,x)) := by
    rw [← hZero t]
    exact (hU w t).mono fun x hx => hx.trans (hRead w 0 t x)
  have hV₁ (w : List Space) (t : I) : (V w t : Space → E) =ᵐ[volume] orderedDerivative w (profileSlabTimeSlice T g 1 t) :=
    (hV w t).mono fun x hx => hx.trans (hRead w 1 t x)
  refine ⟨U,V,?_,?_,hU₀,hV₁,hUV⟩
  · intro m t w e _
    have hSm : ContDiff ℝ ∞ (fun x => g (t,x)) := by
      rw [← hZero t]
      exact profileSlabTimeSlice_contDiff hT hg 0 t
    exact spatialWeakDerivative_of_differentiable_ae
      ((contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w hSm.contDiffOn)).differentiable (by simp))
      e (hU₀ w t) (hU₀ (e::w) t)
  · intro m t w e _
    have hSm := profileSlabTimeSlice_contDiff hT hg 1 t
    exact spatialWeakDerivative_of_differentiable_ae
      ((contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w hSm.contDiffOn)).differentiable (by simp))
      e (hV₁ w t) (hV₁ (e::w) t)

end ChaplyginBlowup.Acoustic
