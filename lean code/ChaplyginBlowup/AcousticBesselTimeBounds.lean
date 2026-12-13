import ChaplyginBlowup.BesselDoubleGainTraceJets
import ChaplyginBlowup.AcousticBesselQuantitativeL2

/-! Quantitative (L^2_t) bounds for the same weak derivative families
used in the ordinary Jacobi source. Only the retained input word
requires a derivative of the acoustic field. -/

noncomputable section

open MeasureTheory Filter ContinuousLinearMap

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

theorem besselGradient_coordinate_bound_le_three (i : Fin 3) :
    max ‖besselGradientL2 i‖ (∑ d : Fin 3, ‖besselHessianL2 d i‖) ≤ 3 := by
  refine max_le ((norm_besselGradientL2_le i).trans (by norm_num)) ?_
  exact (Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => norm_besselHessianL2_le d i).trans_eq
    (by simp)

theorem bessel_coordinate_bound_le_three :
    max 1 (max ‖besselL2‖ (∑ d : Fin 3, ‖besselGradientL2 d‖)) ≤ 3 := by
  refine max_le (by norm_num) (max_le (norm_besselL2_le.trans (by norm_num)) ?_)
  exact (Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => norm_besselGradientL2_le d).trans_eq
    (by simp)

set_option maxHeartbeats 6500000 in
theorem exists_besselGradient_timeL2_wordBound {T : ℝ} (m : ℕ) (i : Fin 3)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo m U) :
    let C := max ‖besselGradientL2 i‖ (∑ d : Fin 3, ‖besselHessianL2 d i‖)
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = (besselGradientL2 i).compLpL 2 (timeMeasure T) (U []) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+1) V ∧
      ∀ l : List (Fin 3), l.length ≤ m+1 →
        ‖V (l.map axis)‖ ≤ C*‖U ((l.drop (l.length-m)).map axis)‖ := by
  intro C
  obtain ⟨V,hV₀,hV,hNorm⟩ := exists_besselGradient_timeL2Jets m i U hU
  refine ⟨V,hV₀,hV,?_⟩
  intro l hl
  have hLen : (l.map axis).length ≤ m+1 := by simpa only [List.length_map] using hl
  have h := hNorm (l.map axis) hLen
  by_cases hLow : l.length ≤ m
  · have hMapLow : (l.map axis).length ≤ m := by simpa only [List.length_map] using hLow
    simp only [besselGradientJetCost,besselGradientInputWord,if_pos hMapLow] at h
    simpa only [Nat.sub_eq_zero_of_le hLow,List.drop_zero] using h.trans
      (mul_le_mul_of_nonneg_right (le_max_left ‖besselGradientL2 i‖ _) (norm_nonneg _))
  have hSub : l.length-m = 1 := by omega
  have hMapLow : ¬(l.map axis).length ≤ m := by simpa only [List.length_map] using hLow
  simp only [besselGradientJetCost,besselGradientInputWord,if_neg hMapLow] at h
  have hAxis : ‖(l.map axis).headD 0‖ ≤ 1 := by
    cases l with
    | nil => simp
    | cons j l => simp [axis,PiLp.norm_single]
  have hCost : ‖(l.map axis).headD 0‖*(∑ d : Fin 3, ‖besselHessianL2 d i‖) ≤ C :=
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) hAxis).trans (le_max_right _ _)
  have hTail : (l.map axis).tail = l.tail.map axis := by cases l <;> rfl
  rw [hSub,List.drop_one,← hTail]
  exact h.trans (mul_le_mul_of_nonneg_right hCost (norm_nonneg _))

theorem exists_bessel_timeL2_wordBound {T : ℝ} (m : ℕ)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo m U) :
    let C := max 1 (max ‖besselL2‖ (∑ d : Fin 3, ‖besselGradientL2 d‖))
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = besselL2.compLpL 2 (timeMeasure T) (U []) ∧
      HasTimeL2SpatialWeakDerivativesTo (m+2) V ∧
      ∀ l : List (Fin 3),
        ‖V (l.map axis)‖ ≤ C*‖U ((l.drop (l.length-m)).map axis)‖ := by
  intro C
  obtain ⟨V,hV₀,hV,hNorm⟩ := exists_besselL2_timeL2Jets m U hU
  exact ⟨V,hV₀,hV,fun l => (hNorm l).trans
    (mul_le_mul_of_nonneg_right (norm_besselMapAtCoordinateWord_le m l) (norm_nonneg _))⟩

theorem besselHessian_timeL2_bounds {T : ℝ} (m : ℕ) (i j : Fin 3)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo m U) :
    let V (l : List Space) := (besselHessianL2 i j).compLpL 2 (timeMeasure T) (U l)
    HasTimeL2SpatialWeakDerivativesTo m V ∧ ∀ l, ‖V l‖ ≤ ‖U l‖ := by
  intro V
  let A := (besselHessianL2 i j).compLpL 2 (timeMeasure T)
  refine ⟨hU.map (besselHessianL2 i j)
    (fun e _ _ h => besselHessianL2_preserves_weakDerivative h i j),?_⟩
  intro l
  have hA : ‖A‖ ≤ 1 :=
    ((besselHessianL2 i j).norm_compLpL_le (p := 2) (μ := timeMeasure T)).trans
      (norm_besselHessianL2_le i j)
  simpa only [one_mul] using A.le_of_opNorm_le hA (U l)

theorem exists_besselPair_timeJets_bound {T : ℝ} {n : ℕ} (hn : 1 ≤ n) (i : Fin 3)
    (P Q : List Space → TimeL2 T SpatialL2)
    (hP : HasTimeL2SpatialWeakDerivativesTo n P)
    (hQ : HasTimeL2SpatialWeakDerivativesTo (n-1) Q) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, V [] t = besselGradientL2 i (P [] t)-besselL2 (Q [] t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) V ∧
      ∀ l : List (Fin 3), l.length ≤ n+1 →
        ‖V (l.map axis)‖ ≤ 3*(‖P ((l.drop (l.length-n)).map axis)‖+
          ‖Q ((l.drop (l.length-(n-1))).map axis)‖) := by
  obtain ⟨G,hG₀,hG,hGbd⟩ := exists_besselGradient_timeL2_wordBound n i P hP
  obtain ⟨W,hW₀,hW,hWbd⟩ := exists_bessel_timeL2_wordBound (n-1) Q hQ
  have hN : n-1+2 = n+1 := by omega
  refine ⟨G-W,?_,hG.sub (hN ▸ hW),?_⟩
  · have hGrep : ∀ᵐ t ∂timeMeasure T, G [] t = besselGradientL2 i (P [] t) := by
      rw [hG₀]
      exact (besselGradientL2 i).coeFn_compLpL _
    have hWrep : ∀ᵐ t ∂timeMeasure T, W [] t = besselL2 (Q [] t) := by
      rw [hW₀]
      exact besselL2.coeFn_compLpL _
    filter_upwards [Lp.coeFn_sub (G []) (W []),hGrep,hWrep] with t ht hg hw
    change (G []-W []) t = _
    rw [show (G []-W []) t = G [] t-W [] t from ht,hg,hw]
  · intro l hl
    change ‖G (l.map axis)-W (l.map axis)‖ ≤ _
    rw [mul_add]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (hGbd l hl).trans (mul_le_mul_of_nonneg_right
        (besselGradient_coordinate_bound_le_three i) (norm_nonneg _))
    · exact (hWbd l).trans (mul_le_mul_of_nonneg_right
        bessel_coordinate_bound_le_three (norm_nonneg _))

end ChaplyginBlowup.Sobolev
