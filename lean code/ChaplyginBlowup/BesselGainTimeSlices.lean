import ChaplyginBlowup.BesselGainTraceJets

/-! The same one-order Bessel gain holds for square-integrable time
slices. Only the requested spatial direction needs a common a.e. set. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

set_option maxHeartbeats 15000000 in
theorem exists_besselGradient_timeL2Jets {T : ℝ} (m : ℕ) (i : Fin 3)
    (U : List Space → TimeL2 T SpatialL2)
    (hU : ∀ (l : List Space) (e : Space), l.length < m →
      ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (U l t) (U (e::l) t)) :
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = (besselGradientL2 i).compLpL 2 (timeMeasure T) (U []) ∧
      (∀ (l : List Space) (e : Space), l.length < m+1 →
        ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative e (V l t) (V (e::l) t)) ∧
      ∀ l, l.length ≤ m+1 →
        ‖V l‖ ≤ besselGradientJetCost m i l*‖U (besselGradientInputWord m l)‖ := by
  let τ := timeMeasure T
  let G := (besselGradientL2 i).compLpL 2 τ
  let B (k : Fin 3) := (besselHessianL2 k i).compLpL 2 τ
  let V (l : List Space) : TimeL2 T SpatialL2 :=
    if l.length ≤ m then G (U l)
    else match l with
      | [] => 0
      | e::j => ∑ k : Fin 3, e k • B k (U j)
  have hLow (l : List Space) (hl : l.length ≤ m) : V l = G (U l) := by
    simp only [V,if_pos hl]
  have hTop (l : List Space) (hl : l.length = m) (e : Space) :
      V (e::l) = ∑ k : Fin 3, e k • B k (U l) := by
    simp only [V,List.length_cons,hl,Nat.not_succ_le_self,if_false]
  have hLowSlice (l : List Space) (hl : l.length ≤ m) : ∀ᵐ t ∂τ, V l t = besselGradientL2 i (U l t) := by
    rw [hLow l hl]
    exact (besselGradientL2 i).coeFn_compLpL (U l)
  have hTopSlice (l : List Space) (hl : l.length = m) (e : Space) :
      ∀ᵐ t ∂τ, V (e::l) t = ∑ k : Fin 3, e k • besselHessianL2 k i (U l t) := by
    let F (k : Fin 3) := e k • B k (U l)
    have hF (k : Fin 3) : ∀ᵐ t ∂τ, F k t = e k • besselHessianL2 k i (U l t) := by
      filter_upwards [Lp.coeFn_smul (e k) (B k (U l)),(besselHessianL2 k i).coeFn_compLpL (U l)]
        with t h₁ h₂
      change F k t = e k • B k (U l) t at h₁
      change B k (U l) t = _ at h₂
      rw [h₁,h₂]
    rw [hTop l hl e]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ F,ae_all_iff.mpr hF] with t hSum ht
    change (∑ k, F k) t = _
    rw [show (∑ k, F k) t = ∑ k, F k t from hSum]
    exact Finset.sum_congr rfl fun k _ => ht k
  refine ⟨V,hLow [] (Nat.zero_le m),?_,?_⟩
  · intro l e hl
    have hl₀ : l.length ≤ m := by omega
    by_cases hlt : l.length < m
    · have hl₁ : (e::l).length ≤ m := by simp only [List.length_cons]; omega
      filter_upwards [hLowSlice l hl₀,hLowSlice (e::l) hl₁,hU l e hlt] with t hv₀ hv₁ hw
      rw [hv₀,hv₁]
      exact besselGradientL2_preserves_weakDerivative hw i
    · filter_upwards [hLowSlice l hl₀,hTopSlice l (by omega) e] with t hv₀ hv₁
      rw [hv₀,hv₁]
      exact spatialWeakDerivative_of_axis_family (fun k => besselHessianL2 k i (U l t))
        (fun k => besselGradientL2_hasWeakDerivative (U l t) k i) e
  · intro l hl
    by_cases h : l.length ≤ m
    · rw [hLow l h,besselGradientJetCost,if_pos h,besselGradientInputWord,if_pos h]
      exact G.le_of_opNorm_le ((besselGradientL2 i).norm_compLpL_le (p := 2) (μ := τ)) _
    · cases l with
      | nil => simp at h
      | cons e l =>
        have hm : l.length = m := by simp only [List.length_cons] at hl h; omega
        rw [hTop l hm e,besselGradientJetCost,if_neg h,besselGradientInputWord,if_neg h]
        change ‖∑ k : Fin 3, e k • B k (U l)‖ ≤
          (‖e‖*∑ k : Fin 3, ‖besselHessianL2 k i‖)*‖U l‖
        simp only [Finset.mul_sum,Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_smul]
          calc
            _ ≤ ‖e k‖*(‖besselHessianL2 k i‖*‖U l‖) :=
              mul_le_mul_of_nonneg_left
                ((B k).le_of_opNorm_le ((besselHessianL2 k i).norm_compLpL_le (p := 2) (μ := τ)) _)
                (norm_nonneg _)
            _ ≤ ‖e‖*(‖besselHessianL2 k i‖*‖U l‖) :=
              mul_le_mul_of_nonneg_right (PiLp.norm_apply_le e k) (by positivity)
            _ = _ := by ring)

end ChaplyginBlowup.Sobolev
