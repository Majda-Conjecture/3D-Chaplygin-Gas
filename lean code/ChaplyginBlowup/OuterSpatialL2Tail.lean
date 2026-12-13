import ChaplyginBlowup.OuterOldWindowSobolevTail
import ChaplyginBlowup.SoundConservativeSpatialTraceRate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! On every old time slice the pointwise limiting spatial jet is the strong L²
sum of the actual coordinate increments. The estimate is uniform on that slice. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] in
/-- The Bochner-space sum represents the difference of the pointwise limits
even when the individual unperturbed functions need not be square integrable. -/
theorem exists_spatialL2_difference_of_summable_increments
    (u : ℕ → Space → E) (v : Space → E) (D : ℕ → HilbertSpatialL2 E)
    (hD : ∀ k, (D k : Space → E) =ᵐ[volume] fun x => u (k+1) x-u k x)
    {b : ℕ → ℝ} (hb : Summable b) (hBound : ∀ k, ‖D k‖ ≤ b k)
    (hLim : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun k => u k x) atTop (𝓝 (v x))) :
    ∃ U : HilbertSpatialL2 E, (U : Space → E) =ᵐ[volume] (fun x => v x-u 0 x) ∧
      Tendsto (fun k => ∑ i ∈ Finset.range k, D i) atTop (𝓝 U) ∧ ‖U‖ ≤ ∑' i, b i := by
  let U := ∑' k, D k
  have hSum : Tendsto (fun k => ∑ i ∈ Finset.range k, D i) atTop (𝓝 U) :=
    (hb.of_norm_bounded hBound).hasSum.tendsto_sum_nat
  refine ⟨U,?_,hSum,tsum_of_norm_bounded hb.hasSum hBound⟩
  obtain ⟨φ,hφ,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hSum).exists_seq_tendsto_ae
  have hTel (k : ℕ) : (⇑(∑ i ∈ Finset.range k, D i)) =ᵐ[volume] fun x => u k x-u 0 x := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range k) D,ae_all_iff.mpr hD] with x hx hd
    rw [hx]
    simp only [hd]
    exact Finset.sum_range_sub (fun i => u i x) k
  filter_upwards [hAe,hLim,ae_all_iff.mpr hTel] with x hs hl ht
  have hSub := (hl.comp hφ.tendsto_atTop).sub (tendsto_const_nhds (x := u 0 x))
  exact tendsto_nhds_unique (hs.congr fun i => ht (φ i)) hSub

/-- Once a word lies below the increasing regularity schedule, the error from
stage `n` is represented in L² with the original inverse-frequency budget.
No two-derivative loss is needed for this L² conclusion. -/
theorem exists_outer_coordinate_L2_tail {z : ℝ} (hz : 2 ≤ z)
    (q : ℕ → ℕ) (hq : Monotone q) (u : ℕ → Space → E) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (D : ℕ → List Space → HilbertSpatialL2 E)
    (hD : ∀ n, HasSpatialWeakDerivativesTo (q n) (D n))
    (h₀ : ∀ n, (D n [] : Space → E) =ᵐ[volume] fun x => u (n+1) x-u n x)
    (w : List (Fin 3)) (n : ℕ) (hw : w.length ≤ q n)
    (hSize : ∀ i, n ≤ i → ‖D i (w.map axis)‖ ≤ (outerLayerFrequency z i)⁻¹)
    (v : Space → E)
    (hLim : ∀ x, Tendsto (fun i => orderedDerivative (w.map axis) (u i) x) atTop (𝓝 (v x))) :
    ∃ U : HilbertSpatialL2 E,
      (U : Space → E) =ᵐ[volume] (fun x => v x-orderedDerivative (w.map axis) (u n) x) ∧
      ‖U‖ ≤ 2*(outerLayerFrequency z n)⁻¹ := by
  let J (i : ℕ) := orderedDerivative (w.map axis) (u (n+i))
  have rep (i : ℕ) : (D (n+i) (w.map axis) : Space → E) =ᵐ[volume] fun x => J (i+1) x-J i x := by
    have h := (hD (n+i)).ae_eq_orderedDerivative_of_smoothBase
      ((hu (n+i+1)).sub (hu (n+i))) (h₀ (n+i)) (w.map axis)
      (by simpa only [List.length_map] using hw.trans (hq (Nat.le_add_right n i)))
    filter_upwards [h] with x hx
    rw [hx,orderedDerivative_sub isOpen_univ _ (hu _).contDiffOn (hu _).contDiffOn (mem_univ x)]
    rfl
  have shifted (x : Space) : Tendsto (fun i => J i x) atTop (𝓝 (v x)) := by
    simpa only [J,Nat.add_comm n] using (tendsto_add_atTop_iff_nat n).2 (hLim x)
  have hs := (outerLayerFrequency_inverse_tail hz n).1
  obtain ⟨U,hU,_,hb⟩ := exists_spatialL2_difference_of_summable_increments J v
    (fun i => D (n+i) (w.map axis)) rep hs (fun i => hSize (n+i) (Nat.le_add_right n i))
    (Eventually.of_forall shifted)
  exact ⟨U,by simpa only [J,Nat.add_zero] using hU,hb.trans (outerLayerFrequency_inverse_tail_le_twice hz n)⟩

end ChaplyginBlowup.Acoustic
