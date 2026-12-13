import ChaplyginBlowup.JacobiRegularVelocityFromBackground
import ChaplyginBlowup.FiniteSobolevWordNorm

/-! Finite coefficient data on a closed slab are extended constantly in
time only to obtain representatives of spatial multipliers. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem clampedSpatialCoefficient_word_measurable {T : ℝ} (hT : 0 ≤ T)
    {f : SpaceTime → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 T ×ˢ (univ : Set Space))) (l : List Space) :
    AEStronglyMeasurable (fun z : SpaceTime =>
      orderedDerivative l (fun x : Space => f (projIcc 0 T hT z.1,x)) z.2)
        ((timeMeasure T).prod (volume : Measure Space)) := by
  let S := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  let L := l.map fun e => ((0,e) : SpaceTime)
  rw [← slabVolume_eq_prod T]
  have hMeas : AEStronglyMeasurable (orderedDerivative L f) (slabVolume T) :=
    (orderedDerivative_contDiffOn hS L hf).continuousOn
      |>.aestronglyMeasurable hS.measurableSet
  refine hMeas.congr ((ae_restrict_mem (μ := (volume : Measure SpaceTime))
    hS.measurableSet).mono fun z hz => ?_)
  have he : (fun x : Space => f (projIcc 0 T hT z.1,x)) = fun x : Space => f (z.1,x) := by
    funext x
    rw [projIcc_of_mem hT (Ioo_subset_Icc_self hz.1)]
  change orderedDerivative L f z =
    orderedDerivative l (fun x : Space => f (projIcc 0 T hT z.1,x)) z.2
  rw [he]
  have hs := orderedDerivativeWithin_spaceSlice isOpen_Ioo.uniqueDiffOn hf hz.1 l z.2
  change orderedDerivativeWithin S L f z = _ at hs
  rwa [orderedDerivativeWithin_eqOn_open hS (Subset.rfl) L f hz] at hs

set_option maxHeartbeats 6000000 in
theorem exists_finite_spatialCoefficient_word_caps {I E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (m : ℕ) (f : I → Space → E) (J : I → List Space → HilbertSpatialL2 E)
    (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hJ : ∀ t, HasSpatialWeakDerivativesTo m (J t))
    (hRep : ∀ t l, l.length ≤ m → (J t l : Space → E) =ᵐ[volume] orderedDerivative l (f t))
    {H : ℝ} (hH : 0 ≤ H) (hNorm : ∀ t k, k ≤ m → spatialWordMaximum (J t) k ≤ H) :
    ∃ B : List Space → ℝ, (∀ l, 0 ≤ B l) ∧
      ∀ l, l.length+2 ≤ m → ∀ t x, ‖orderedDerivative l (f t) x‖ ≤ B l := by
  obtain ⟨C,hC,hSup⟩ := exists_smoothHilbert_wordSupBound (K := E)
  let d (w : List Space) := (w.map (fun e => 3*‖e‖)).prod*H
  have hd (w : List Space) : 0 ≤ d w := by
    refine mul_nonneg (List.prod_nonneg ?_) hH
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    positivity
  let B (l : List Space) := C*∑ i : Fin 3, (d l+2*d (axis i::l)+d (axis i::axis i::l))
  refine ⟨B,fun l => mul_nonneg hC.le (sum_nonneg fun i _ => by
    exact add_nonneg (add_nonneg (hd l) (mul_nonneg (by norm_num) (hd (axis i::l)))) (hd _)),
    ?_⟩
  intro l hl t x
  have h (w : List Space) (hw : w.length ≤ m) : ‖J t w‖ ≤ d w :=
    (norm_finiteSpatialWeakWord_le (J t) (hJ t) w hw).trans
      (mul_le_mul_of_nonneg_left (hNorm t _ hw) (List.prod_nonneg (by
        intro y hy
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
        positivity)))
  refine (hSup (fun w => orderedDerivative w (f t)) (J t) m
    (fun w => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w (hf t).contDiffOn))
    (fun _ _ _ => rfl) (hRep t) l hl x).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact sum_le_sum fun i _ => add_le_add
    (add_le_add (h _ (by omega))
      (mul_le_mul_of_nonneg_left (h _ (by simp only [List.length_cons]; omega)) (by norm_num)))
    (h _ (by simp only [List.length_cons]; omega))

end ChaplyginBlowup.Acoustic
