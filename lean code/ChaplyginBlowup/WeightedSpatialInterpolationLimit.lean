import ChaplyginBlowup.WeightedCutoffJetLimit
import ChaplyginBlowup.WeightedSpatialInterpolation
import ChaplyginBlowup.CoordinateJetNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Extend the counted estimate to decaying fields using the same
scaled cutoffs that are already used in the compact-data reduction. -/

noncomputable section

open Filter Set MeasureTheory Finset
open scoped ContDiff Topology ENNReal

namespace ChaplyginBlowup.Sobolev

private def cutoffField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Space → E) (k : ℕ) (x : Space) : E :=
  Acoustic.outerCutoff ((k:ℝ)+1) x • g x

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem cutoff_coordinateJet_tendsto (μ : Measure Space)
    {g : Space → E} (hg : ContDiff ℝ ∞ g)
    (l : List (Fin 3)) (hg₂ : ∀ n ≤ l.length, MemLp (iteratedFDeriv ℝ n g) 2 μ) :
    Tendsto (fun k => eLpNorm (coordinateJet (cutoffField g k) l-coordinateJet g l) 2 μ) atTop (𝓝 0) := by
  let n := l.length
  let w : Fin n → Fin 3 := l.get
  have hw : List.ofFn w = l := List.ofFn_get l
  have hK (k : ℕ) : ContDiff ℝ ∞ (cutoffField g k) := (Acoustic.outerCutoff_smooth _).smul hg
  obtain ⟨C,hC,hBound⟩ := scaledCutoff_jet_bound
    (Acoustic.outerCutoff_smooth 1) (Acoustic.outerCutoff_compact one_pos) (E := E) n
  let D (x : Space) := (∑ i ∈ Finset.range (n+1), ((n.choose i:ℝ)*C i)*
    ‖iteratedFDeriv ℝ (n-i) g x‖)+‖iteratedFDeriv ℝ n g x‖
  have hD : MemLp D 2 μ :=
    (memLp_finsetSum (Finset.range (n+1))
      (fun i _ => (hg₂ (n-i) (Nat.sub_le _ _)).norm.const_mul ((n.choose i:ℝ)*C i))).add
      (hg₂ n le_rfl).norm
  have hD₀ (x : Space) : 0 ≤ D x := by
    dsimp only [D]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (by positivity) (hC i)) (norm_nonneg _)) (norm_nonneg _)
  have hχ (r : ℝ) (x : Space) : Acoustic.outerCutoff 1 (r⁻¹ • x) = Acoustic.outerCutoff r x := by
    simp only [Acoustic.outerCutoff,Acoustic.cutoffScale,smul_smul,mul_one,mul_inv_rev]
    rw [mul_comm (4:ℝ)⁻¹ r⁻¹]
  have hF (k : ℕ) : (fun y : Space => Acoustic.outerCutoff 1 (((k:ℝ)+1)⁻¹ • y) • g y) =
      cutoffField g k := funext fun x => by rw [hχ] <;> rfl
  apply Acoustic.l2_vanish_dominated (D := D)
  · intro k
    exact (continuousOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ _ (hK k).contDiffOn).continuousOn).aestronglyMeasurable.sub
      (continuousOn_univ.mp
        (orderedDerivative_contDiffOn isOpen_univ _ hg.contDiffOn).continuousOn).aestronglyMeasurable
  · exact hD.eLpNorm_ne_top
  · intro k
    filter_upwards with x
    rw [Real.norm_of_nonneg (hD₀ x),Pi.sub_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hw]
      have h := hBound hg ((k:ℝ)+1) (le_add_of_nonneg_left (Nat.cast_nonneg k)) x
      rw [hF k] at h
      exact (norm_coordinateJet_le_iteratedFDeriv (hK k) n w x).trans h
    · rw [← hw]
      exact norm_coordinateJet_le_iteratedFDeriv hg n w x
  · filter_upwards with x
    filter_upwards [eventually_cutoff_eq_germ g x] with k hk
    have hk' : cutoffField g k =ᶠ[𝓝 x] g := hk
    rw [Pi.sub_apply,← hw,← iteratedFDeriv_apply_axes_eq_coordinateJet (hK k),
      ← iteratedFDeriv_apply_axes_eq_coordinateJet hg,(hk'.iteratedFDeriv ℝ n).eq_of_nhds,sub_self]

set_option maxHeartbeats 10700000 in
theorem weighted_coordinateJet_interpolation_of_memLp
    {g : Space → E} (hg : ContDiff ℝ ∞ g)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw₀ : ∀ x, 0 ≤ w x)
    {L : ℝ} (hL : 0 ≤ L) (hDw : ∀ i : Fin 3, ∀ x, ‖directional (axis i) w x‖ ≤ L*w x)
    {m : ℕ} (hm : 0 < m) {U V : ℝ} (hU : 0 < U) (hV : 0 ≤ V)
    (hgBoundedLp : MemLp g ∞ (densityMeasure w)) (hLow : lpNorm g ∞ (densityMeasure w) ≤ U)
    (hg₂ : ∀ n ≤ m, MemLp (iteratedFDeriv ℝ n g) 2 (densityMeasure w))
    (hHigh : ∀ l : List (Fin 3), l.length ≤ m →
      eLpNorm (coordinateJet g l) 2 (densityMeasure w) ≤ ENNReal.ofReal V)
    {j : ℕ} (hj : j ≤ m) {l : List (Fin 3)} (hl : l.length ≤ j) :
    eLpNorm (coordinateJet g l) (spatialInterpolationExponent m j) (densityMeasure w) ≤
      ENNReal.ofReal ((2*(m:ℝ)+L)^((j:ℝ)*((m:ℝ)-j)/2)*U^(1-(j:ℝ)/m)*V^((j:ℝ)/m)) := by
  let μ := densityMeasure w
  letI : IsLocallyFiniteMeasure μ :=
    IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume) hw.continuous
  let p := spatialInterpolationExponent m j
  let f := cutoffField g
  let H := (2*(m:ℝ)+L)^((j:ℝ)*((m:ℝ)-j)/2)*U^(1-(j:ℝ)/m)
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) := (Acoustic.outerCutoff_smooth _).smul hg
  have hfK (k : ℕ) : HasCompactSupport (f k) :=
    (Acoustic.outerCutoff_compact (show 0 < (k:ℝ)+1 by positivity)).smul_right
  have hJet {G : Space → E} (hG : ContDiff ℝ ∞ G) (s : List (Fin 3)) :
      Continuous (coordinateJet G s) :=
    (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hG.contDiffOn)).continuous
  have hNorm₀ (k : ℕ) : lpNorm (f k) ∞ μ ≤ U := by
    have hMem : MemLp (f k) ∞ μ := (hf k).continuous.memLp_of_hasCompactSupport (hfK k)
    have h := eLpNorm_mono_ae (p := ∞) (μ := μ) (f := f k) (g := g)
      (Eventually.of_forall fun x => by
        have hχ := Acoustic.outerCutoff_range ((k:ℝ)+1) x
        change ‖Acoustic.outerCutoff ((k:ℝ)+1) x • g x‖ ≤ ‖g x‖
        rw [norm_smul,Real.norm_of_nonneg hχ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hχ.2)
    have hNorm : lpNorm (f k) ∞ μ ≤ lpNorm g ∞ μ := by
      simpa only [toReal_eLpNorm hMem.1,toReal_eLpNorm hgBoundedLp.1] using
        ENNReal.toReal_mono hgBoundedLp.eLpNorm_ne_top h
    exact hNorm.trans hLow
  have hBound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ s : List (Fin 3), s.length ≤ m →
      lpNorm (coordinateJet (f k) s) 2 μ ≤ V+ε := by
    simp_rw [← mem_coordinateWordsThrough]
    apply (eventually_all_finset _).mpr
    intro s hs
    have hLim := cutoff_coordinateJet_tendsto μ hg s
      (fun n hn => hg₂ n (hn.trans (mem_coordinateWordsThrough.mp hs)))
    filter_upwards [hLim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with k hk
    let u := coordinateJet (f k) s
    let v := coordinateJet g s
    have hU : MemLp u 2 μ := (hJet (hf k) s).memLp_of_hasCompactSupport
      (coordinateJet_hasCompactSupport (hfK k) s)
    have hv := hJet hg s
    have hE : eLpNorm u 2 μ ≤ ENNReal.ofReal (V+ε) := by
      calc
        _ = eLpNorm ((u-v)+v) 2 μ := by rw [sub_add_cancel]
        _ ≤ eLpNorm (u-v) 2 μ + eLpNorm v 2 μ :=
          eLpNorm_add_le (hU.1.sub hv.aestronglyMeasurable) hv.aestronglyMeasurable (by norm_num)
        _ ≤ _ := (add_le_add hk.le (hHigh s (mem_coordinateWordsThrough.mp hs))).trans_eq (by
          rw [ENNReal.ofReal_add hV hε.le,add_comm])
    rwa [← ofReal_lpNorm hU,ENNReal.ofReal_le_ofReal_iff (add_nonneg hV hε.le)] at hE
  have hPoint (x : Space) : Tendsto (fun k => coordinateJet (f k) l x) atTop (𝓝 (coordinateJet g l x)) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_cutoff_eq_germ g x] with k hk
    let a : Fin l.length → Fin 3 := l.get
    have ha : List.ofFn a = l := List.ofFn_get l
    have hk' : f k =ᶠ[𝓝 x] g := hk
    rw [← ha,← iteratedFDeriv_apply_axes_eq_coordinateJet (hf k),← iteratedFDeriv_apply_axes_eq_coordinateJet hg]
    rw [(hk'.iteratedFDeriv ℝ l.length).eq_of_nhds]
  have hTop (ε : ℝ) (hε : 0 < ε) :
      eLpNorm (coordinateJet g l) p μ ≤ ENNReal.ofReal (H*(V+ε)^((j:ℝ)/m)) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ))
      (f := fun k => coordinateJet (f k) l) ?_ (fun k => (hJet (hf k) l).aestronglyMeasurable)
      (Eventually.of_forall hPoint)
    filter_upwards [hBound ε hε] with k hk
    have h := weighted_coordinateJet_interpolation (hf k) (hfK k) hw hw₀ hL hDw hm hU
      (add_pos_of_nonneg_of_pos hV hε) (hNorm₀ k) hk hj hl
    have hF : MemLp (coordinateJet (f k) l) p μ :=
      (hJet (hf k) l).memLp_of_hasCompactSupport (coordinateJet_hasCompactSupport (hfK k) l)
    rw [← ofReal_lpNorm hF]
    exact ENNReal.ofReal_le_ofReal h
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlV : Tendsto (fun k => V+ε k) atTop (𝓝 V) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := V)).add hε
  have hCont : Continuous (fun V₀ : ℝ => ENNReal.ofReal (H*V₀^((j:ℝ)/m))) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const (by positivity)))
  have hLim : Tendsto (fun k => ENNReal.ofReal (H*(V+ε k)^((j:ℝ)/m))) atTop
      (𝓝 (ENNReal.ofReal (H*V^((j:ℝ)/m)))) := hCont.continuousAt.tendsto.comp hlV
  exact ge_of_tendsto' hLim (fun k => hTop (ε k) (by dsimp only [ε]; positivity))

end ChaplyginBlowup.Sobolev
