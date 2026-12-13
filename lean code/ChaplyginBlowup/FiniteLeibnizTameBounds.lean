import ChaplyginBlowup.WeakSobolevCommutatorSum
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.SpatialWordTimeControl
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.TimeSobolevTrace

/-! Quantitative bounds for the actual finite Leibniz sums. At most
one input uses its highest Sobolev order in each term. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal ContDiff

namespace ChaplyginBlowup

open TimeSobolev

variable {K L E : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 16000000 in
theorem exists_finiteLeibniz_tame_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a : List Space → Space → K) (A : List Space → HilbertSpatialL2 K)
      (U : List Space → HilbertSpatialL2 L) (w : HilbertSpatialL2 E) (P : K →L[ℝ] L →L[ℝ] E)
      (I S : List (Fin 3)) {b n mA : ℕ},
    5 ≤ b → b ≤ n → n ≤ mA → I.length ≤ n → I.length+S.length ≤ n+2 → I.length+S.length ≤ mA →
    (∀ l, ContDiff ℝ ∞ (a l)) →
    (∀ l (i : Fin 3) x, fderiv ℝ (a l) x (axis i) = a (axis i::l) x) →
    (∀ l : List Space, l.length ≤ mA → (A l : Space → K) =ᵐ[volume] a l) →
    HasSpatialWeakDerivativesTo mA A → HasSpatialWeakDerivativesTo n U →
    (∀ᵐ x ∂(volume : Measure Space), w x =
      ((derivativePartitions I).map (fun J => P (a ((J.1++S).map axis) x) (U (J.2.map axis) x))).sum) →
    ∀ {A₀ A₁ U₀ U₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ →
    (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) → (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
    (∀ k ≤ mA, spatialWordMaximum A k ≤ A₁) → (∀ k ≤ n, spatialWordMaximum U k ≤ U₁) →
    ‖w‖ ≤ (2:ℝ)^I.length*(C*‖P‖)*(A₁*U₀+A₀*U₁) := by
  obtain ⟨C,hC,hTame⟩ := exists_shiftedProduct_spatialWordSum_bound (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro a A U w P I S b n mA hb hbn hNA hI hLen hLA ha hDa hA hWA hWU hRep
    A₀ A₁ U₀ U₁ hA₀ hA₁ hU₀ hU₁ hAlow hUlow hAhigh hUhigh
  let c := (2:ℝ)^I.length*(C*‖P‖)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hh (ε : ℝ) (hε : 0 < ε) : ‖w‖ ≤ c*(A₁*(U₀+ε)+A₀*U₁) := by
    obtain ⟨hMem,hBound⟩ := hTame a A U ha hDa I S b n mA hb hbn hNA hI hLen hLA
      hA (fun l hl e => hWA l e hl) (fun l hl e => hWU l e hl)
      hA₀ (add_pos_of_nonneg_of_pos hU₀ hε) hAlow
      (fun k hk => (hUlow k hk).trans (le_add_of_nonneg_right hε.le)) hAhigh hUhigh P
    let f (J : List (Fin 3) × List (Fin 3)) (x : Space) :=
      P (a ((J.1++S).map axis) x) (U (J.2.map axis) x)
    let H := ((derivativePartitions I).map f).sum
    have hRead : (w : Space → E) =ᵐ[volume] H := by
      filter_upwards [hRep] with x hx
      rw [hx]
      let L := Pi.evalAddMonoidHom (fun _ : Space => E) x
      change ((derivativePartitions I).map fun J => f J x).sum = L H
      simp only [H,map_list_sum,List.map_map,Function.comp_def] <;> rfl
    change MemLp H 2 volume at hMem
    change lpNorm H 2 volume ≤ _ at hBound
    have hn : ‖w‖ = lpNorm H 2 volume := by
      rw [Lp.norm_def,eLpNorm_congr_ae hRead,toReal_eLpNorm hMem.1]
    rw [hn]
    have hMax : max (A₁*(U₀+ε)) (A₀*U₁) ≤ A₁*(U₀+ε)+A₀*U₁ :=
      max_le (le_add_of_nonneg_right (mul_nonneg hA₀.le hU₁))
        (le_add_of_nonneg_left (mul_nonneg hA₁ (add_nonneg hU₀ hε.le)))
    refine hBound.trans ?_
    change (2:ℝ)^I.length*(C*‖P‖*max (A₁*(U₀+ε)) (A₀*U₁)) ≤
      ((2:ℝ)^I.length*(C*‖P‖))*(A₁*(U₀+ε)+A₀*U₁)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hMax hc
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < c*A₁+1 := by positivity
  have hδ := hh (ε/(c*A₁+1)) (div_pos hε hd)
  have hNum : c*A₁*(ε/(c*A₁+1)) ≤ ε := by
    calc
      _ ≤ (c*A₁+1)*(ε/(c*A₁+1)) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (div_nonneg hε.le hd.le)
      _ = ε := by field_simp [ne_of_gt hd]
  calc
    ‖w‖ ≤ _ := hδ
    _ = c*(A₁*U₀+A₀*U₁)+c*A₁*(ε/(c*A₁+1)) := by ring
    _ ≤ _ := add_le_add le_rfl hNum

set_option maxHeartbeats 15000000 in
theorem exists_finiteLeibniz_timeL2_tame_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (a : ℝ → List Space → Space → K) (A : ℝ → List Space → HilbertSpatialL2 K)
      (U : List Space → TimeL2 T (HilbertSpatialL2 L)) (w : TimeL2 T (HilbertSpatialL2 E))
      (P : K →L[ℝ] L →L[ℝ] E) (I S : List (Fin 3)) {b n mA : ℕ},
    5 ≤ b → b ≤ n → n ≤ mA → I.length ≤ n → I.length+S.length ≤ n+2 → I.length+S.length ≤ mA →
    (∀ᵐ t ∂timeMeasure T, ∀ l, ContDiff ℝ ∞ (a t l)) →
    (∀ᵐ t ∂timeMeasure T, ∀ l (i : Fin 3) x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) →
    (∀ᵐ t ∂timeMeasure T, ∀ l : List Space, l.length ≤ mA → (A t l : Space → K) =ᵐ[volume] a t l) →
    (∀ᵐ t ∂timeMeasure T, HasSpatialWeakDerivativesTo mA (A t)) →
    HasTimeL2SpatialWeakDerivativesTo n U →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), w t x =
      ((derivativePartitions I).map (fun J => P (a t ((J.1++S).map axis) x) (U (J.2.map axis) t x))).sum) →
    ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
    (∀ᵐ t ∂timeMeasure T, ∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) →
    (∀ᵐ t ∂timeMeasure T, ∀ k ≤ mA, spatialWordMaximum (A t) k ≤ A₁) →
    ‖w‖ ≤ (2:ℝ)^I.length*(C*‖P‖)*(A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨C,hC,hTame⟩ := exists_finiteLeibniz_tame_bound (K := K) (L := L) (E := E)
  refine ⟨2*C,by positivity,?_⟩
  intro T a A U w P I S b n mA hb hbn hmn hI hLen hLA ha hDa hA hWA hU hRep A₀ A₁ hA₀ hA₁ hAlow hAhigh
  let u₀ := timeSpatialWordControl U b
  let u₁ := timeSpatialWordControl U n
  let c := (2:ℝ)^I.length*((2*C)*‖P‖)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hU₀ := timeSpatialWordControl_dominates U b
  have hU₁ := timeSpatialWordControl_dominates U n
  apply norm_timeL2_le_of_tame_timeSlices w u₀ u₁ hc hA₀.le hA₁
    (hU₀.mono fun _ h => h.1) (hU₁.mono fun _ h => h.1)
  filter_upwards [ha,hDa,hA,hWA,hU.coordinateSlices,hRep,hAlow,hAhigh,hU₀,hU₁]
    with t hcₐ hDc hRa hW hU hRep hLow hHigh h₀ h₁
  let X (l : List Space) := coordinateJetEvaluation l (fun j => U (j.map axis) t)
  have hX : HasSpatialWeakDerivativesTo n X :=
    fun l e hl => coordinateJetEvaluation_finiteWeakDerivative _ hU l hl e
  have hXw (l : List (Fin 3)) : X (l.map axis) = U (l.map axis) t := coordinateJetEvaluation_map_axis l _
  have hXm (k : ℕ) : spatialWordMaximum X k = spatialWordMaximum (fun l => U l t) k := by
    simp only [spatialWordMaximum,hXw]
  have h := hTame (a t) (A t) X (w t) P I S hb hbn hmn hI hLen hLA
    hcₐ hDc hRa hW hX (by simpa only [hXw] using hRep)
    hA₀ hA₁ h₀.1 h₁.1 hLow (fun k hk => (hXm k).le.trans (h₀.2 k hk))
    hHigh (fun k hk => (hXm k).le.trans (h₁.2 k hk))
  let X₀ := A₁*u₀ t
  let X₁ := A₀*u₁ t
  have hAlign : X₀+X₁ ≤ 2*max X₀ X₁ :=
    (add_le_add (le_max_left X₀ X₁) (le_max_right X₀ X₁)).trans_eq (two_mul _).symm
  change ‖w t‖ ≤ c*max X₀ X₁
  refine h.trans ((mul_le_mul_of_nonneg_left hAlign (by positivity)).trans_eq ?_)
  dsimp only [c]
  ring

end ChaplyginBlowup
