import ChaplyginBlowup.ClosedPhysicalMixedSobolevTrace
import ChaplyginBlowup.CoordinateJetNorm

/-! The strong physical traces used for the state and residual in
`eq:round7-residual-allorder-before-gate` on the full spatial domain.
One extra uniformly square-integrable time slice gives continuity at
the highest required grade. It is used for membership only. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Ray Sobolev TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 14000000 in
/-- Construct actual time traces of every spatial word through grade
`q`. Each trace is the L² class of the corresponding derivative on the
same field, also at the two time faces. -/
theorem exists_closedSlab_physicalL2Jets_to {T : ℝ} (hT : 0 < T) (q : ℕ)
    (F : SpaceTime → E) (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (B : ℕ → ℕ → ℝ) (hB : ∀ i ≤ q+1, ∀ m, 0 ≤ B i m)
    (hJets : ∀ i ≤ q+1, ∀ (t : Icc (0:ℝ) T) m,
      let J := iteratedFDeriv ℝ m (profileSlabTimeSlice T F i t)
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ B i m) :
    ∃ U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 E),
      (∀ i l (t : Icc (0:ℝ) T), (U i l t : Space → E) =ᵐ[volume]
        orderedDerivative l (profileSlabTimeSlice T F i.val t)) ∧
      (∀ i m (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => U i l t)) ∧
      (∀ (i : Fin q) l (t : Icc (0:ℝ) T),
        HasDerivWithinAt (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t) ∧
      ∀ (i : Fin (q+1)) (m : ℕ) (w : Fin m → Fin 3) (t : Icc (0:ℝ) T),
        ‖U i ((List.ofFn w).map axis) t‖ ≤ B i.val m := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  let J (i : ℕ) (z : SpaceTime) := iteratedDerivWithin i (fun r => F (r,z.2)) I z.1
  let v (w : List Space) := w.map fun e => ((0:ℝ),e)
  let W (i : ℕ) (l : List Space) := orderedDerivativeWithin S (v l) (J i)
  have hJ (i : ℕ) : ContDiffOn ℝ ∞ (J i) S := profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hF i
  have hW (i : ℕ) (l : List Space) : ContDiffOn ℝ ∞ (W i l) S :=
    orderedDerivativeWithin_contDiffOn hS (hJ i) _
  have read (i : ℕ) (l : List Space) (t : I) (x : Space) :
      W i l (t,x) = orderedDerivative l (profileSlabTimeSlice T F i t) x :=
    orderedDerivativeWithin_spaceSlice hI (hJ i) t.property l x
  have timeDeriv {u : SpaceTime → E} (hu : ContDiffOn ℝ ∞ u S) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => u (s,x)) (fderivWithin ℝ u S (t,x) (1,0)) I t := by
    have hPath : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (t:ℝ) I x)
    have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
    have hd := (hu.differentiableOn (by simp) (t,x) hz).hasFDerivWithinAt
    have hMap : MapsTo (fun r : ℝ => (r,x)) I S := fun _ hs => ⟨hs,mem_univ x⟩
    exact hd.comp_hasDerivWithinAt (t:ℝ) hPath hMap
  have baseRate (i : ℕ) : EqOn (fun z => fderivWithin ℝ (J i) S z (1,0)) (J (i+1)) S := by
    rintro ⟨t,x⟩ ht
    change fderivWithin ℝ (J i) S (t,x) (1,0) = iteratedDerivWithin (i+1) (fun s => F (s,x)) I t
    rw [iteratedDerivWithin_succ]
    exact ((timeDeriv (hJ i) ⟨t,ht.1⟩ x).derivWithin (hI t ht.1)).symm
  have rate (i : ℕ) (l : List Space) (t : I) (x : Space) :
      HasDerivWithinAt (fun s => W i l (s,x)) (W (i+1) l (t,x)) I t := by
    have ht : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
    have he := orderedDerivativeWithin_slab_directional hT (v l) (1,0) (hJ i) ht
    have hc := orderedDerivativeWithin_congr_eqOn (baseRate i) (v l) ht
    exact (timeDeriv (hW i l) t x).congr_deriv (he.symm.trans hc)
  let P (l : List Space) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => Space) E l.get
  have bound (i : ℕ) (hi : i ≤ q+1) (l : List Space) (t : I) :
      MemLp (fun x => W i l (t,x)) 2 volume ∧ lpNorm (fun x => W i l (t,x)) 2 volume ≤ ‖P l‖*B i l.length := by
    let f := profileSlabTimeSlice T F i t
    have hf := profileSlabTimeSlice_contDiff hT hF i t
    have he : (fun x => W i l (t,x)) = P l ∘ iteratedFDeriv ℝ l.length f := by
      funext x
      rw [read i l t x]
      have h := iteratedFDeriv_apply_directionWord l.length l.get hf x
      rw [List.ofFn_get] at h
      exact h.symm
    have hj := hJets i hi t l.length
    rw [he]
    refine ⟨(P l).comp_memLp' hj.1,?_⟩
    have hp (x : Space) : ‖(P l ∘ iteratedFDeriv ℝ l.length f) x‖ ≤
        (‖P l‖ • (fun y => ‖iteratedFDeriv ℝ l.length f y‖)) x := (P l).le_opNorm _
    have hNorm := lpNorm_mono_real (hj.1.norm.const_smul ‖P l‖) hp
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg (P l)),lpNorm_norm hj.1.1] at hNorm
    exact hNorm.trans (mul_le_mul_of_nonneg_left hj.2 (norm_nonneg (P l)))
  let u (i : Fin (q+1)) (l : List Space) (t : I) :=
    (bound i.val (by omega) l t).1.toLp (fun x => W i l (t,x))
  have cont (i : Fin (q+1)) (l : List Space) : Continuous (u i l) := by
    let C : ℝ≥0 := ⟨‖P l‖*B (i.val+1) l.length,
      mul_nonneg (norm_nonneg (P l)) (hB _ (by omega) _)⟩
    apply (LipschitzWith.of_dist_le_mul (K := C) ?_).continuous
    intro t s
    dsimp only [u]
    rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp,toReal_eLpNorm ((bound i.val (by omega) l t).1.sub
      (bound i.val (by omega) l s).1).1]
    exact lpNorm_closedSlice_sub_le_of_rate (hW (i.val+1) l).continuousOn (rate i.val l) s t
      (fun r => (bound (i.val+1) (by omega) l r).1)
      (fun r hr => (bound (i.val+1) (by omega) l ⟨r,uIcc_subset_Icc s.property t.property hr⟩).2)
  let U (i : Fin (q+1)) (l : List Space) : Trace T (HilbertSpatialL2 E) := ⟨u i l,cont i l⟩
  have rep (i : Fin (q+1)) (l : List Space) (t : I) :
      (U i l t : Space → E) =ᵐ[volume] (fun x => W i.val l (t,x)) :=
    (bound i.val (by omega) l t).1.coeFn_toLp
  have readU (i : Fin (q+1)) (l : List Space) (t : I) :
      (U i l t : Space → E) =ᵐ[volume] orderedDerivative l (profileSlabTimeSlice T F i.val t) :=
    (rep i l t).mono fun x hx => hx.trans (read i.val l t x)
  refine ⟨U,readU,?_,?_,?_⟩
  · intro i m t l e _
    have hSm := profileSlabTimeSlice_contDiff hT hF i.val t
    exact spatialWeakDerivative_of_differentiable_ae
      ((contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hSm.contDiffOn)).differentiable (by simp))
      e (readU i l t) (readU i (e::l) t)
  · intro i l t
    have h₁ : i.val+1 ≤ q+1 := by omega
    have h₂ : i.val+2 ≤ q+1 := by omega
    obtain ⟨D,D',h₀,h₁rep,hDer⟩ := exists_closedPhysicalL2TimeTrace hT.le
      (B := ‖P l‖*B (i.val+1) l.length) (C := ‖P l‖*B (i.val+2) l.length)
      (mul_nonneg (norm_nonneg (P l)) (hB _ h₁ _)) (mul_nonneg (norm_nonneg (P l)) (hB _ h₂ _))
      (W i.val l) (W (i.val+1) l) (W (i.val+2) l)
      (hW (i.val+1) l).continuousOn (hW (i.val+2) l).continuousOn (rate i.val l) (rate (i.val+1) l)
      (fun s => (bound _ (by omega) _ s).1) (bound _ h₁ _) (bound _ h₂ _)
    have hEq : D = U i.castSucc l := ContinuousMap.ext fun s => Lp.ext ((h₀ s).trans (rep i.castSucc l s).symm)
    have hEq' : D' = U i.succ l := ContinuousMap.ext fun s => Lp.ext ((h₁rep s).trans (rep i.succ l s).symm)
    rw [← hEq,← hEq']
    exact hDer t
  · intro i m w t
    let f := profileSlabTimeSlice T F i.val t
    have hf := profileSlabTimeSlice_contDiff hT hF i.val t
    have hPt (x : Space) : ‖orderedDerivative ((List.ofFn w).map axis) f x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ := by
      exact norm_coordinateJet_le_iteratedFDeriv hf m w x
    have hMem := hJets i.val (by omega) t m
    have h := lpNorm_mono_real hMem.1.norm hPt
    rw [lpNorm_norm hMem.1.1] at h
    have he := readU i ((List.ofFn w).map axis) t
    have hMemWord := (Lp.memLp (U i ((List.ofFn w).map axis) t)).ae_eq he
    rw [← toReal_eLpNorm hMemWord.1, ← eLpNorm_congr_ae he, ← Lp.norm_def] at h
    exact h.trans hMem.2

end ChaplyginBlowup.Acoustic
