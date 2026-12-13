import ChaplyginBlowup.WeakSobolevCommutatorSum
import ChaplyginBlowup.FiniteCoordinateWeakJets
import ChaplyginBlowup.SpatialWordTimeControl
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! Time norm of a Leibniz product with a fixed ordered derivative
already placed on the coefficient. The two Sobolev orders are kept
separate because the Bessel terms have different derivative gains. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

set_option maxHeartbeats 17000000 in
theorem exists_shiftedSpatialProduct_timeL2_bound {K L E : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (a : ℝ → List Space → Space → K) (A : ℝ → List Space → HilbertSpatialL2 K)
      (U : List Space → TimeL2 T (HilbertSpatialL2 L))
      (P : K →L[ℝ] L →L[ℝ] E) (I S : List (Fin 3)) (b n mA : ℕ),
      5 ≤ b → b ≤ n → n ≤ mA → I.length ≤ n →
      I.length+S.length ≤ n+2 → I.length+S.length ≤ mA →
      HasTimeL2SpatialWeakDerivativesTo n U →
      ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ᵐ t ∂timeMeasure T,
        (∀ l, ContDiff ℝ ∞ (a t l)) ∧
        (∀ l (i : Fin 3) x, fderiv ℝ (a t l) x (axis i) = a t (axis i::l) x) ∧
        (∀ l : List Space, l.length ≤ mA → (A t l : Space → K) =ᵐ[volume] a t l) ∧
        HasSpatialWeakDerivativesTo mA (A t) ∧
        (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
        (∀ k ≤ mA, spatialWordMaximum (A t) k ≤ A₁)) →
      ∀ V : TimeL2 T (Lp E 2 (volume : Measure Space)),
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V t x = ((derivativePartitions I).map (fun p y =>
          P (a t ((p.1++S).map axis) y) (U (p.2.map axis) t y))).sum x) →
      ‖V‖ ≤ (2:ℝ)^I.length*(C*‖P‖)*
        (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨C,hC,hTame⟩ := exists_shiftedProduct_spatialWordSum_bound (K := K) (L := L) (E := E)
  refine ⟨C,hC,?_⟩
  intro T a A U P I S b n mA hb hbn hnA hI hIS hISA hU A₀ A₁ hA₀ hA₁ hA V hV
  let u₀ := timeSpatialWordControl U b
  let u₁ := timeSpatialWordControl U n
  let scale := (2:ℝ)^I.length*(C*‖P‖)
  have hs : 0 ≤ scale := by positivity
  have hu₀ := timeSpatialWordControl_dominates U b
  have hu₁ := timeSpatialWordControl_dominates U n
  apply norm_timeL2_le_of_tame_timeSlices V u₀ u₁ hs hA₀.le hA₁
    (hu₀.mono fun _ h => h.1) (hu₁.mono fun _ h => h.1)
  filter_upwards [hA,hV,hU.coordinateSlices,hu₀,hu₁] with t ht htV htU ht₀ ht₁
  obtain ⟨hSmooth,hDer,hRep,hWeak,hLow,hHigh⟩ := ht
  let X (l : List Space) := coordinateJetEvaluation l (fun j => U (j.map axis) t)
  have hX : HasSpatialWeakDerivativesTo n X := by
    intro l e hl
    exact coordinateJetEvaluation_weakDerivative_of_length _ l e
      (fun j hLen i => htU j (by simpa only [hLen] using hl) i)
  have hAxis (l : List (Fin 3)) : X (l.map axis) = U (l.map axis) t :=
    coordinateJetEvaluation_map_axis l _
  have hMax (j : ℕ) : spatialWordMaximum X j = spatialWordMaximum (fun l => U l t) j := by
    simp only [spatialWordMaximum,hAxis]
  let F := ((derivativePartitions I).map fun p (x : Space) =>
    P (a t ((p.1++S).map axis) x) (X (p.2.map axis) x)).sum
  have hEq : (V t : Space → E) =ᵐ[volume] F := by
    change ∀ᵐ x ∂(volume : Measure Space), V t x = F x
    simpa only [F,hAxis] using htV
  have hSlice {δ : ℝ} (hδ : 0 < δ) :
      ‖V t‖ ≤ scale*max (A₁*(u₀ t+δ)) (A₀*u₁ t) := by
    have h := hTame (a t) (A t) X hSmooth hDer I S b n mA hb hbn hnA hI hIS hISA
      hRep (fun l hl e => hWeak l e hl) (fun l hl e => hX l e hl)
      hA₀ (add_pos_of_nonneg_of_pos ht₀.1 hδ)
      hLow (fun j hj => (hMax j).trans_le ((ht₀.2 j hj).trans (le_add_of_nonneg_right hδ.le)))
      hHigh (fun j hj => (hMax j).trans_le (ht₁.2 j hj)) P
    change MemLp F 2 _ ∧ lpNorm F 2 volume ≤
      (2:ℝ)^I.length*(C*‖P‖*max (A₁*(u₀ t+δ)) (A₀*u₁ t)) at h
    rw [Lp.norm_def,eLpNorm_congr_ae hEq,toReal_eLpNorm h.1.1]
    simpa only [scale,mul_assoc] using h.2
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hProd : Tendsto (fun j => A₁*(u₀ t+δ j)) atTop (𝓝 (A₁*u₀ t)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := u₀ t)).add hδ).const_mul A₁
  exact ge_of_tendsto' ((hProd.max tendsto_const_nhds).const_mul scale)
    (fun j => hSlice (show 0 < δ j by dsimp only [δ]; positivity))

end ChaplyginBlowup.TimeSobolev
