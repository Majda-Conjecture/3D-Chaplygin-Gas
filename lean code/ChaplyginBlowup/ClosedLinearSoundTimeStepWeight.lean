import ChaplyginBlowup.ClosedLinearSoundTimeRows
import ChaplyginBlowup.OrderedWordDirectionalWeight
import ChaplyginBlowup.OrderedWordClmProductTotalWeight

/-! The actual linear time recurrence pays one total derivative per
step. Normalization is a scalar on the finished time slice. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open DerivativeWeight Ray

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 32500000 in
theorem closedLinearSound_timeStep_le_totalWeight {T : ℝ} (hT : 0 < T)
    {ν : Measure Space} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre) (F u : SpaceTime → AcousticFibre)
    (n m b : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) {a r C Fcap : ℝ} (H : ℕ → ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hC : 0 ≤ C) (hH : ∀ j ≤ n, 0 ≤ H j) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    let J (l : ℕ) (w : Space → AcousticFibre) (x : Space) := q • orderedWordJet axis w x l
    let U (j : ℕ) := profileSlabTimeSlice T u j t
    let G := profileSlabTimeSlice T F n t
    let B (i : Option (Fin 3)) (j : ℕ) := profileSlabTimeSlice T (A i) j t
    (∀ i, ContDiffOn ℝ ∞ (A i) S) → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ u S →
    (∀ (s : Icc (0:ℝ) T) x, HasDerivWithinAt (fun v => u (v,x)) (closedLinearSoundRate A F u (s,x))
      (Icc 0 T) (s:ℝ)) →
    (∀ j ≤ n, ∀ l ≤ m, ∀ x, ‖orderedWordJet axis (B none j) x l‖ ≤ C*weight (l+j+1) a r) →
    (∀ j ≤ n, ∀ (i : Fin 3) l, l ≤ m → ∀ x, ‖orderedWordJet axis (B (some i) j) x l‖ ≤ C*weight (l+j) a r) →
    (∀ j ≤ n, ∀ l ≤ m+1, MemLp (J l (U j)) p ν ∧ lpNorm (J l (U j)) p ν ≤ H j*weight (l+j+b) a r) →
    (MemLp (J m G) p ν ∧ lpNorm (J m G) p ν ≤ Fcap*weight (m+n+1+b) a r) →
    MemLp (J m (U (n+1))) p ν ∧ lpNorm (J m (U (n+1))) p ν ≤
      (Fcap+12*C*(∑ j ∈ Finset.range (n+1), H (n-j)))*weight (m+n+1+b) a r := by
  intro S J U G B hA hF hu hRate hB₀ hB₁ hU hG
  have hUs (j : ℕ) : ContDiff ℝ ∞ (U j) := profileSlabTimeSlice_contDiff hT hu j t
  have hBs (i : Option (Fin 3)) (j : ℕ) : ContDiff ℝ ∞ (B i j) := profileSlabTimeSlice_contDiff hT (hA i) j t
  have hGs : ContDiff ℝ ∞ G := profileSlabTimeSlice_contDiff hT hF n t
  have hJmeas (l : ℕ) (w : Space → AcousticFibre) (hw : ContDiff ℝ ∞ w) : AEStronglyMeasurable (J l w) ν := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l → Fin 3 => AcousticFibre)).symm
    have hWord (v : Fin l → Fin 3) : Continuous (orderedDerivative (List.ofFn (axis ∘ v)) w) :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hw.contDiffOn)).continuous
    have h := (L.continuous.comp (continuous_pi hWord)).const_smul q
    exact h.aestronglyMeasurable
  have hJadd (f g : Space → AcousticFibre) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      J m (f+g) = J m f+J m g := by
    funext x
    have hs : orderedWordJet axis (f+g) x m = orderedWordJet axis f x m+orderedWordJet axis g x m := by
      apply PiLp.ext
      intro w
      exact orderedDerivative_add isOpen_univ _ hf.contDiffOn hg.contDiffOn (mem_univ x)
    simp only [J,hs,Pi.add_apply,smul_add]
  have hJsum {ι : Type} (s : Finset ι) (f : ι → Space → AcousticFibre) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
      J m (∑ i ∈ s, f i) = ∑ i ∈ s, J m (f i) := by
    funext x
    have hs : orderedWordJet axis (∑ i ∈ s, f i) x m = ∑ i ∈ s, orderedWordJet axis (f i) x m := by
      apply PiLp.ext
      intro w
      let ds := List.ofFn (axis ∘ w)
      let eval : FiniteL2Array (Fin m → Fin 3) AcousticFibre →L[ℝ] AcousticFibre :=
        PiLp.proj 2 (fun _ : Fin m → Fin 3 => AcousticFibre) w
      change orderedDerivative ds (∑ i ∈ s, f i) x = eval (∑ i ∈ s, orderedWordJet axis (f i) x m)
      have hsum : (∑ i ∈ s, f i) = fun y => ∑ i ∈ s, f i y :=
        funext fun y => Finset.sum_apply y s f
      rw [hsum, map_sum]
      exact orderedDerivative_finset_sum isOpen_univ ds s f
        (fun i hi => (hf i hi).contDiffOn) (mem_univ x)
    simp only [J,hs,Finset.sum_apply,Finset.smul_sum]
  have hJscale (c : ℝ) (f : Space → AcousticFibre) (hf : ContDiff ℝ ∞ f) : J m (c • f) = c • J m f := by
    funext x
    have hs : orderedWordJet axis (c • f) x m = c • orderedWordJet axis f x m := by
      apply PiLp.ext
      intro w
      exact orderedDerivative_map isOpen_univ _ (c • ContinuousLinearMap.id ℝ AcousticFibre) hf.contDiffOn (mem_univ x)
    simp only [J,hs,Pi.smul_apply,smul_comm q c]
  let W := weight (m+n+1+b) a r
  let low (j : ℕ) (x : Space) := B none j x (U (n-j) x)
  let high (j : ℕ) (i : Fin 3) (x : Space) := B (some i) j x (directional (axis i) (U (n-j)) x)
  have hLs (j : ℕ) : ContDiff ℝ ∞ (low j) := (hBs none j).clm_apply (hUs (n-j))
  have hDs (h : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (directional (axis i) (U h)) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ (hUs h).contDiffOn)
  have hHs (j : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (high j i) := (hBs (some i) j).clm_apply (hDs (n-j) i)
  have hHead (f : Space → AcousticFibre →L[ℝ] AcousticFibre) (x : Space) :
      ‖orderedWordJet axis f x 0‖ = ‖f x‖ := by
    simp [orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2]
  have hLow (j : ℕ) (hj : j ≤ n) :
      MemLp ((n.choose j:ℝ) • J m (low j)) p ν ∧
      lpNorm ((n.choose j:ℝ) • J m (low j)) p ν ≤ 3*C*H (n-j)*W := by
    exact memLp_and_lpNorm_orderedWordJet_clm_timeSplit_le_totalWeight hp isOpen_univ id (mem_univ ∘ id)
      axis (B none j) (U (n-j)) q (hBs none j).contDiffOn (hUs (n-j)).contDiffOn m n j 1 b hj
      ha hr hC (hH _ (Nat.sub_le _ _)) (fun x => by simpa only [hHead,zero_add,id_eq] using hB₀ j hj 0 (Nat.zero_le _) x)
      (fun l _ hl x => hB₀ j hj l hl x) (fun l hl => hU _ (Nat.sub_le _ _) l (hl.trans (Nat.le_succ m)))
      (hJmeas m (low j) (hLs j))
  have hHigh (j : ℕ) (hj : j ≤ n) (i : Fin 3) :
      MemLp ((n.choose j:ℝ) • J m (high j i)) p ν ∧
      lpNorm ((n.choose j:ℝ) • J m (high j i)) p ν ≤ 3*C*H (n-j)*W := by
    have hDu (l : ℕ) (hl : l ≤ m) : MemLp (J l (directional (axis i) (U (n-j)))) p ν ∧
        lpNorm (J l (directional (axis i) (U (n-j)))) p ν ≤ H (n-j)*weight (l+(n-j)+(b+1)) a r := by
      have hPrev := hU (n-j) (Nat.sub_le _ _) (l+1) (Nat.succ_le_succ hl)
      obtain ⟨hm,hlp⟩ := memLp_and_lpNorm_orderedWordJet_directional_le id axis (U (n-j)) q l i
        hPrev.1 (hJmeas l _ (hDs (n-j) i))
      have hIndex : l+1+(n-j)+b = l+(n-j)+(b+1) := by omega
      exact ⟨hm,hlp.trans (by simpa only [hIndex,J,id_eq] using hPrev.2)⟩
    have h := memLp_and_lpNorm_orderedWordJet_clm_timeSplit_le_totalWeight hp isOpen_univ id (mem_univ ∘ id)
      axis (B (some i) j) (directional (axis i) (U (n-j))) q (hBs (some i) j).contDiffOn (hDs (n-j) i).contDiffOn
      m n j 0 (b+1) hj ha hr hC (hH _ (Nat.sub_le _ _))
      (fun x => by simpa only [hHead,zero_add,add_zero,id_eq] using hB₁ j hj i 0 (Nat.zero_le _) x)
      (fun l _ hl x => by simpa only [add_zero,id_eq] using hB₁ j hj i l hl x) hDu (hJmeas m (high j i) (hHs j i))
    simpa only [add_zero,show m+n+(b+1) = m+n+1+b by omega,W,J,high,id_eq] using h
  let Q (j : ℕ) := (n.choose j:ℝ) • (low j+∑ i : Fin 3, high j i)
  have hHighSum (j : ℕ) : ContDiff ℝ ∞ (∑ i : Fin 3, high j i) := by
    have he : (∑ i : Fin 3, high j i) = fun x => ∑ i : Fin 3, high j i x :=
      funext fun x => Finset.sum_apply x Finset.univ (high j)
    rw [he]
    exact ContDiff.sum (s := Finset.univ) (f := high j) fun i _ => hHs j i
  have hQs (j : ℕ) : ContDiff ℝ ∞ (Q j) := ((hLs j).add (hHighSum j)).const_smul (n.choose j:ℝ)
  have hQ (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      MemLp (J m (Q j)) p ν ∧ lpNorm (J m (Q j)) p ν ≤ 12*C*H (n-j)*W := by
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hEq : J m (Q j) = (n.choose j:ℝ) • J m (low j)+ ∑ i : Fin 3, (n.choose j:ℝ) • J m (high j i) := by
      change J m ((n.choose j:ℝ) • (low j+∑ i : Fin 3, high j i)) = _
      rw [hJscale (n.choose j:ℝ) (low j+∑ i : Fin 3, high j i) ((hLs j).add (hHighSum j)),
        hJadd (low j) (∑ i : Fin 3, high j i) (hLs j) (hHighSum j),
        hJsum Finset.univ (high j) (fun i _ => hHs j i),smul_add,Finset.smul_sum]
    rw [hEq]
    have hMem (i : Fin 3) (_ : i ∈ Finset.univ) := (hHigh j hj' i).1
    refine ⟨(hLow j hj').1.add (memLp_finsetSum' _ hMem), (lpNorm_add_le (hLow j hj').1 hp).trans ?_⟩
    refine (add_le_add (hLow j hj').2 ((lpNorm_sum_le hMem hp).trans (Finset.sum_le_sum fun i _ =>
      (hHigh j hj' i).2))).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hRec : U (n+1) = G+∑ j ∈ Finset.range (n+1), Q j := by
    funext x
    have h := closedLinearSound_timeRecurrence_rows hT A F u hA hF hu hRate n t x
    simpa only [U,G,Q,low,high,B,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,Nat.cast_smul_eq_nsmul] using h
  have hTotal : ContDiff ℝ ∞ (∑ j ∈ Finset.range (n+1), Q j) := by
    have he : (∑ j ∈ Finset.range (n+1), Q j) = fun x => ∑ j ∈ Finset.range (n+1), Q j x :=
      funext fun x => Finset.sum_apply x (Finset.range (n+1)) Q
    rw [he]
    exact ContDiff.sum (s := Finset.range (n+1)) (f := Q) fun j _ => hQs j
  rw [hRec,hJadd G (∑ j ∈ Finset.range (n+1), Q j) hGs hTotal,
    hJsum (Finset.range (n+1)) Q (fun j _ => hQs j)]
  have hMem (j : ℕ) (hj : j ∈ Finset.range (n+1)) := (hQ j hj).1
  refine ⟨hG.1.add (memLp_finsetSum' _ hMem),(lpNorm_add_le hG.1 hp).trans ?_⟩
  refine (add_le_add hG.2 ((lpNorm_sum_le hMem hp).trans (Finset.sum_le_sum fun j hj => (hQ j hj).2))).trans_eq ?_
  rw [add_mul,Finset.mul_sum,Finset.sum_mul]

end ChaplyginBlowup.Acoustic
