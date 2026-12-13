import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.OuterReferencePeak

/-! The standard spatial Sobolev embedding fixes the curl constant before
the Mach number is chosen. Compare the actual velocity of each finite
layer with the pointwise limit on that layer's whole old window. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 5000000 in
theorem exists_outerHistory_curl_tail_constant :
    ∃ Kcurl : ℝ, 0 < Kcurl ∧ ∀ {μ z T K : ℝ}, 2 ≤ z →
      ∀ (L : ∀ n, ExactOuterLayer μ z n) (q : ℕ → ℕ) (cost : ℕ → ℝ),
      Monotone q → Tendsto q atTop atTop → 3 ≤ q 0 →
      (∀ n, ExactOuterLayerUpdate (q n) K (cost n) (L n) (L (n+1))) →
      (∀ n, T < (L n).target+6*outerSlowWidth z n/μ) →
      Monotone (fun n => (L n).target) → (∀ n, (L n).target ∈ Ico 0 T) →
      Tendsto (fun n => (L n).target) atTop (𝓝 T) →
      ∀ w : Flow, (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (L n).flow.v t x) atTop (𝓝 (w.v t x))) →
      ∀ n t, t ∈ Icc 0 (L n).target → ∀ x,
        ‖curl (w.v t) x-curl ((L n).flow.v t) x‖ ≤ Kcurl*(outerLayerFrequency z n)⁻¹ := by
  obtain ⟨C,hC,hSob⟩ := exists_outer_coordinate_word_bound (E := Space)
  refine ⟨24*C,by positivity,?_⟩
  intro μ z T K hz L q cost hq hTop hThree step hS hMono hWindow hT w hW
  let τ (n : ℕ) := (L n).target
  let S (n : ℕ) := τ n+6*outerSlowWidth z n/μ
  let u (n : ℕ) := (L n).flow
  have hCover (t : ℝ) (ht : t ∈ Ico 0 T) : ∃ j, t < τ j :=
    (hT.eventually (Ioi_mem_nhds ht.2)).exists
  obtain ⟨Z,M,_,_,hd,hJ,hTail⟩ := exists_outer_reference_sound_limit hz u S τ hMono
    (fun n => (L n).solves) (fun j n _ => (hWindow j).2.trans (hS n)) hCover q hq hTop
    (fun n => (step n).velocity) (fun n => (step n).sound)
    (fun n => (step n).velocitySpatial) (fun n => (step n).soundSpatial)
    (fun n => (step n).velocityRep) (fun n => (step n).soundRep) (fun n => (step n).historyBound)
  have hSame (t : ℝ) (ht : t ∈ Ico 0 T) : w.v t = (outerReferenceFlow (Z [])).v t := by
    funext x
    obtain ⟨j,hj⟩ := hCover t ht
    have h := (hJ [] j).tendsto_at (x := (t,x)) ⟨⟨ht.1,hj.le⟩,mem_univ _⟩
    exact tendsto_nhds_unique (hW t ht x) (((WithLp.sndL 2 ℝ ℝ Space).continuous.tendsto _).comp h)
  intro n t ht x
  have htT : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans_lt (hWindow n).2⟩
  rw [hSame t htT]
  have hCol (i : Fin 3) :
      ‖(Z [i] (t,x)).snd-fderiv ℝ ((u n).v t) x (axis i)‖ ≤ C*(2*(outerLayerFrequency z n)⁻¹) := by
    let A (k : ℕ) := fderiv ℝ ((u (n+k)).v t) x (axis i)
    have hSlab (k : ℕ) : t ∈ Icc 0 (τ (n+k)) := ⟨ht.1,ht.2.trans (hMono (Nat.le_add_right n k))⟩
    have hOrd (k : ℕ) : [i].length+2 ≤ q k := hThree.trans (hq (Nat.zero_le k))
    have hs := (outerLayerFrequency_inverse_tail hz n).1
    have ha : Tendsto A atTop (𝓝 ((Z [i] (t,x)).snd)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (g := fun k => (M*2)*(outerLayerFrequency z (n+k))⁻¹) (fun _ => norm_nonneg _)
      · intro k
        rw [norm_sub_rev,mul_assoc]
        exact hTail [i] (n+k) (hOrd _) (t,x) ⟨hSlab k,mem_univ _⟩
      · simpa only [mul_zero] using hs.tendsto_atTop_zero.const_mul (M*2)
    have hSmooth (k : ℕ) : ContDiff ℝ ∞ ((u k).v t) :=
      (L k).solves.smoothV.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun _ => ⟨⟨htT.1,htT.2.trans (hS k)⟩,trivial⟩)
    have hDiff (k : ℕ) : dist (A k) (A k.succ) ≤ C*(outerLayerFrequency z (n+k))⁻¹ := by
      rw [dist_comm,dist_eq_norm]
      let j := n+k
      let s : Icc (0:ℝ) (τ j) := ⟨t,hSlab k⟩
      let f := fun y => (u (j+1)).v t y-(u j).v t y
      have h := hSob (step j).velocity s f ((hSmooth (j+1)).sub (hSmooth j))
        ((step j).velocitySpatial s) ((step j).velocityRep s) [i] (hOrd j) x
      have hn := (norm_le_norm_add_of_nonneg_traces
        (spatialSobolevTraceSize (step j).velocity (q j)) (spatialSobolevTraceSize (step j).sound (q j))
        (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)).trans (step j).historyBound
      apply le_trans _ (h.trans (mul_le_mul_of_nonneg_left hn hC.le))
      change ‖_ - _‖ ≤ ‖fderiv ℝ f x (axis i)‖
      rw [show fderiv ℝ f x = fderiv ℝ ((u (j+1)).v t) x - fderiv ℝ ((u j).v t) x from
        ((hSmooth (j+1)).differentiable (by simp) x).hasFDerivAt.sub
          ((hSmooth j).differentiable (by simp) x).hasFDerivAt |>.fderiv]
      rfl
    have tail := dist_le_tsum_of_dist_le_of_tendsto₀ _ hDiff (hs.mul_left C) ha
    rw [tsum_mul_left] at tail
    simpa only [A,Nat.add_zero,dist_eq_norm,norm_sub_rev] using
      tail.trans (mul_le_mul_of_nonneg_left (outerLayerFrequency_inverse_tail_le_twice hz n) hC.le)
  exact (outerReferenceFlow_curl_error htT Z ((u n).v t) (hd [] _ ⟨htT,mem_univ _⟩) hCol).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
