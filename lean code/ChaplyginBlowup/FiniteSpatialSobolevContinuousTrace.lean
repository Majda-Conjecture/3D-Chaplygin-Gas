import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.SymmetricSlabJetEvolution
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A finite Sobolev trace has continuous bounded spatial representatives.
They are obtained from the same spatial mollifications in L², and the
supremum estimate on their differences gives continuity in time. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology BoundedContinuousFunction

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem boundedContinuous_norm_le_of_ae (f : Space →ᵇ E) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂(volume : Measure Space), ‖f x‖ ≤ M) : ‖f‖ ≤ M := by
  apply (BoundedContinuousFunction.norm_le hM).mpr
  let S := {x : Space | ‖f x‖ ≤ M}
  have hClosed : IsClosed S := isClosed_le f.continuous.norm continuous_const
  have hDense : Dense S := Measure.dense_of_ae h
  have hAll : S = univ := hClosed.closure_eq.symm.trans hDense.closure_eq
  intro x
  have hx : x ∈ S := by rw [hAll]; exact mem_univ x
  exact hx

set_option maxHeartbeats 6200000 in
private theorem exists_sobolevWord_boundedRepresentative (u : List Space → HilbertSpatialL2 E)
    {m : ℕ} (hu : HasSpatialWeakDerivativesTo m u) (l : List Space) (hl : l.length+2 ≤ m) :
    ∃ f : Space →ᵇ E, ((u l : HilbertSpatialL2 E) : Space → E) =ᵐ[volume] (f : Space → E) := by
  obtain ⟨C,hC,hBound⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  let W (n : ℕ) (w : List Space) := spatialMollifier n (u w)
  let J (n : ℕ) := spatialMollifierJetField n l (u [])
  let B (n : ℕ) := lpNorm (spatialMollifierJetKernel n l) 2 (volume : Measure Space)*‖u []‖
  let F (n : ℕ) : Space →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup (J n)
    (spatialMollifierJetField_smooth n l _).continuous (B n) (spatialMollifierJetField_norm_le n l _)
  have hW (n : ℕ) : HasSpatialWeakDerivativesTo m (W n) := by
    intro w e hw
    exact (hu w e hw).spatialTranslationAverage _ _ _
  have hRep (n : ℕ) : (W n l : Space → E) =ᵐ[volume] (F n : Space → E) := by
    change (spatialMollifier n (u l) : Space → E) =ᵐ[volume] J n
    rw [← SymmetricSlabCoefficients.spatialMollifierJet_eq_of_weakDerivativesTo n m u hu l (by omega)]
    exact spatialMollifierJetField_ae n l _
  have hApprox (w : List Space) : Tendsto (fun k => W k w) atTop (𝓝 (u w)) := spatialMollifier_tendsto _
  have hDist (n k : ℕ) : ‖F n-F k‖ ≤ C*∑ i : Fin 3,
      (‖W n l-W k l‖+2*‖W n (axis i::l)-W k (axis i::l)‖+
        ‖W n (axis i::axis i::l)-W k (axis i::axis i::l)‖) := by
    let V (w : List Space) := W n w-W k w
    have hV (w : List Space) (hw : w.length < m) (e : Space) : IsSpatialWeakDerivative e (V w) (V (e::w)) :=
      (hW n w e hw).sub (hW k w e hw)
    have h := (hBound V m hV l hl).1
    apply boundedContinuous_norm_le_of_ae _ (by positivity)
    filter_upwards [h,hRep n,hRep k,Lp.coeFn_sub (W n l) (W k l)] with x hx hn hk hSub
    change ‖V l x‖ ≤ _ at hx
    change V l x = W n l x-W k l x at hSub
    simpa only [hSub,hn,hk,BoundedContinuousFunction.sub_apply] using hx
  let err (n : ℕ) := C*∑ i : Fin 3,
    (‖W n l-u l‖+2*‖W n (axis i::l)-u (axis i::l)‖+‖W n (axis i::axis i::l)-u (axis i::axis i::l)‖)
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h₀ (w : List Space) : Tendsto (fun n => ‖W n w-u w‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using ((hApprox w).sub (tendsto_const_nhds (x := u w))).norm
    have hSum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
      (((h₀ l).add ((h₀ (axis i::l)).const_mul 2)).add (h₀ (axis i::axis i::l))))
    simpa only [err,mul_zero,add_zero,Finset.sum_const_zero] using hSum.const_mul C
  have hDist' (n k : ℕ) : dist (F n) (F k) ≤ err n+err k := by
    rw [dist_eq_norm]
    refine (hDist n k).trans ?_
    dsimp only [err]
    rw [← mul_add,← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Finset.sum_le_sum
    intro i _
    have hTriangle (w : List Space) : ‖W n w-W k w‖ ≤ ‖W n w-u w‖+‖W k w-u w‖ :=
      by simpa only [dist_eq_norm] using dist_triangle_right (W n w) (W k w) (u w)
    linarith only [hTriangle l,hTriangle (axis i::l),hTriangle (axis i::axis i::l)]
  have hCauchy : CauchySeq F := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hErr).2 (ε/2) (by positivity))
    exact ⟨N,fun n hn k hk => (hDist' n k).trans_lt (by linarith only [hN n hn,hN k hk])⟩
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨f,?_⟩
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨s,hs,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp (hApprox l)).exists_seq_tendsto_ae
  filter_upwards [hAE,ae_all_iff.mpr hRep] with x hx hEq
  have he := ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto f).comp
    (hf.comp hs.tendsto_atTop)
  exact tendsto_nhds_unique hx (he.congr (fun n => (hEq (s n)).symm))

set_option maxHeartbeats 8400000 in
/-- For a continuous `H^m` jet, all words through order `m-2` have
representatives continuous in the bounded continuous function norm. -/
theorem exists_finiteSobolev_boundedSpatialTrace {T : ℝ} (m : ℕ)
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ B : List Space → Trace T (Space →ᵇ E), ∀ l : List Space, l.length+2 ≤ m → ∀ t,
      (U l t : Space → E) =ᵐ[volume] (B l t : Space → E) := by
  classical
  obtain ⟨C,hC,hBound⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  have hExists (l : List Space) (hl : l.length+2 ≤ m) (t : Icc (0:ℝ) T) :=
    exists_sobolevWord_boundedRepresentative (fun w => U w t) (hU t) l hl
  choose F hF using hExists
  have hCont (l : List Space) (hl : l.length+2 ≤ m) : Continuous (F l hl) := by
    rw [continuous_iff_continuousAt]
    intro t
    let err (s : Icc (0:ℝ) T) := C*∑ i : Fin 3,
      (‖U l s-U l t‖+2*‖U (axis i::l) s-U (axis i::l) t‖+
        ‖U (axis i::axis i::l) s-U (axis i::axis i::l) t‖)
    have hE : Continuous err := continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (((U l).continuous.sub continuous_const).norm.add
        (continuous_const.mul ((U (axis i::l)).continuous.sub continuous_const).norm)).add
        ((U (axis i::axis i::l)).continuous.sub continuous_const).norm)
    have hE₀ : err t = 0 := by simp [err]
    have hOne (s : Icc (0:ℝ) T) : ‖F l hl s-F l hl t‖ ≤ err s := by
      let z (w : List Space) := U w s-U w t
      have hz (w : List Space) (hw : w.length < m) (e : Space) : IsSpatialWeakDerivative e (z w) (z (e::w)) :=
        (hU s w e hw).sub (hU t w e hw)
      apply boundedContinuous_norm_le_of_ae _ (by dsimp only [err]; positivity)
      filter_upwards [(hBound z m hz l hl).1,hF l hl s,hF l hl t,Lp.coeFn_sub (U l s) (U l t)] with x hx hs ht hZ
      change z l x = U l s x-U l t x at hZ
      simpa only [hZ,hs,ht,BoundedContinuousFunction.sub_apply] using hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hLimit : Tendsto err (𝓝 t) (𝓝 0) :=
      (hE.tendsto t).mono_right (le_of_eq (congrArg nhds hE₀))
    exact squeeze_zero (fun _ => norm_nonneg _) hOne hLimit
  let B (l : List Space) : Trace T (Space →ᵇ E) :=
    if hl : l.length+2 ≤ m then ⟨F l hl,hCont l hl⟩ else 0
  refine ⟨B,?_⟩
  intro l hl t
  rw [show B l = ⟨F l hl,hCont l hl⟩ from dif_pos hl]
  exact hF l hl t

end ChaplyginBlowup
