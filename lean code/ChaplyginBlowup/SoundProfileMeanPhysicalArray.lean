import ChaplyginBlowup.SoundProfileMeanPhysicalMixedBounds
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! The spatial array of the actual mean has both physical norms. The
position of the weight is outside the differentiated mean in every slot. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 9250000 in
theorem profileMean_physicalTimeArray_bounds_of_totalWeight {T a R A r H : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hH : 0 ≤ H)
    (M : SpaceTime → SoundState) (hM : ContDiffOn ℝ ∞ M (Icc 0 T ×ˢ (univ : Set Space)))
    (j m b : ℕ) (t : Icc (0:ℝ) T) :
    let χ := conjugatingWeight a R
    let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
    let J (l : ℕ) (x : Space) := orderedWordJet axis (profileSlabTimeSlice T u j t) x l
    let e (x : Space) := soundFibreEquiv (profileSlabTimeSlice T M j t x)
    let μ := densityMeasure fun x => (χ x)^2
    let K (x : Space) := orderedWordJet axis e x m
    let C := (3:ℝ)^m*(2:ℝ)^(m+4*(m+1)^3)*(H*weight (m+j+b) A r)
    (∀ l ≤ m, MemLp (J l) 2 volume ∧ lpNorm (J l) 2 volume ≤ H*weight (l+j+b) A r ∧
      ∀ x, ‖J l x‖ ≤ H*weight (l+j+b) A r) →
    MemLp K 2 μ ∧ lpNorm K 2 μ ≤ C ∧ ∀ x, χ x*‖K x‖ ≤ C ∧ ‖K x‖ ≤ C := by
  intro χ u J e μ K C hJ
  let W := Fin m → Fin 3
  let V (w : W) := orderedDerivative ((List.ofFn w).map axis) e
  let D := (2:ℝ)^(m+4*(m+1)^3)*(H*weight (m+j+b) A r)
  have hV (w : W) : (MemLp (V w) 2 μ ∧ lpNorm (V w) 2 μ ≤ D) ∧
      ∀ x, χ x*‖V w x‖ ≤ D ∧ ‖V w x‖ ≤ D := by
    have h := profileMean_physicalTimeWord_bounds_of_totalWeight hT ha hUpper hR hA hr hH M hM
      j m b t 1 (List.ofFn w) (by simp)
    simpa only [V,D,e,χ,μ,one_smul,soundFibreEquiv_apply] using
      (h (fun l hl => by simpa only [one_smul] using hJ l hl))
  have hSlot (x : Space) (w : W) : K x w = V w x := by
    change orderedDerivative (List.ofFn (axis ∘ w)) e x = orderedDerivative ((List.ofFn w).map axis) e x
    rw [List.map_ofFn]
  classical
  let entry (x : Space) (w : W) : FiniteL2Array W AcousticFibre := PiLp.single 2 w (V w x)
  have hDecomp (x : Space) : K x = ∑ w : W, entry x w := by
    apply PiLp.ext
    intro w
    rw [hSlot]
    change V w x = (PiLp.proj 2 (fun _ : W => AcousticFibre) (𝕜 := ℝ) w) (∑ v : W, entry x v)
    rw [map_sum,Finset.sum_eq_single w]
    · change V w x = entry x w w
      simp [entry]
    · intro v _ hv
      change entry x v w = 0
      simp [entry,PiLp.single_apply,Ne.symm hv]
    · simp
  have hNorm (x : Space) : ‖K x‖ ≤ ∑ w : W, ‖V w x‖ := by
    calc
      _ = ‖∑ w : W, entry x w‖ := congrArg norm (hDecomp x)
      _ ≤ ∑ w : W, ‖entry x w‖ := norm_sum_le univ (entry x)
      _ = _ := by simp only [entry,PiLp.norm_single]
  let N (w : W) (x : Space) := ‖V w x‖
  let F := ∑ w : W, N w
  have hF : MemLp F 2 μ := memLp_finsetSum' _ fun w _ => (hV w).1.1.norm
  have hKCont : Continuous K := by
    have he : ContDiff ℝ ∞ e := soundFibreEquiv.contDiff.comp (profileSlabTimeSlice_contDiff hT hM j t)
    simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 he m
  have hDom (x : Space) : ‖K x‖ ≤ F x := by simpa only [F,N,Finset.sum_apply] using hNorm x
  have hCard : (∑ _w : W, D) = C := by
    simp only [C,D,W,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  refine ⟨hF.mono hKCont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (hDom x).trans (le_abs_self _)),?_,?_⟩
  · refine (lpNorm_mono_real hF hDom).trans ((lpNorm_sum_le (fun w _ => (hV w).1.1.norm) (by norm_num)).trans ?_)
    refine (sum_le_sum fun w _ => ?_).trans_eq hCard
    rw [lpNorm_norm (hV w).1.1.aestronglyMeasurable]
    exact (hV w).1.2
  · intro x
    refine ⟨?_,((hNorm x).trans (sum_le_sum fun w _ => ((hV w).2 x).2)).trans_eq hCard⟩
    calc
      _ ≤ χ x*(∑ w : W, ‖V w x‖) := mul_le_mul_of_nonneg_left (hNorm x) (conjugatingWeight_pos a R x).le
      _ ≤ _ := by
        rw [mul_sum,← hCard]
        exact sum_le_sum fun w _ => ((hV w).2 x).1

end ChaplyginBlowup.Acoustic
