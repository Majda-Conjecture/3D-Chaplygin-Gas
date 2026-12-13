import ChaplyginBlowup.TimeGraphFirstCoefficient
import ChaplyginBlowup.PhysicalMassProjection

/-! A coefficient continuous at the slab endpoints and smooth in its
interior suffices for the graph product. Move the evaluation times into
the interior and use the existing strong L² multiplier convergence. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.TimeSobolev

open Acoustic

local notation "H" => HilbertSpatialL2 ℂ
local notation "dt" => ((1,0):SpaceTime)
local notation "Op" => ℂ →L[ℝ] ℂ

private def interiorTimeScale (n : ℕ) : ℝ := 1-((n:ℝ)+2)⁻¹

private def towardSlabInterior (T : ℝ) (n : ℕ) (z : SpaceTime) : SpaceTime :=
  (T/2+interiorTimeScale n*(z.1-T/2),z.2)

private theorem interiorTimeScale_bounds (n : ℕ) :
    0 ≤ interiorTimeScale n ∧ interiorTimeScale n < 1 := by
  have h : (1:ℝ) < (n:ℝ)+2 := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith
  have h' : 0 < ((n:ℝ)+2)⁻¹ := inv_pos.mpr (zero_lt_one.trans h)
  have h'' : ((n:ℝ)+2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
  exact ⟨sub_nonneg.mpr h'',sub_lt_self _ h'⟩

private theorem interiorTimeScale_tendsto : Tendsto interiorTimeScale atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
  have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  change Tendsto (fun n : ℕ => 1-((n:ℝ)+2)⁻¹) atTop (𝓝 1)
  simpa only [sub_zero] using hOne.sub hInv

private theorem towardSlabInterior_mapsTo {T : ℝ} (hT : 0 < T) (n : ℕ) :
    MapsTo (towardSlabInterior T n) (Icc 0 T ×ˢ (univ : Set Space))
      (Ioo 0 T ×ˢ (univ : Set Space)) := by
  intro z hz
  let b := interiorTimeScale n
  have hb := interiorTimeScale_bounds n
  have h₀ : 0 < (1-b)*(T/2) := mul_pos (sub_pos.mpr hb.2) (half_pos hT)
  have h₁ : 0 ≤ b*z.1 := mul_nonneg hb.1 hz.1.1
  have h₂ : 0 ≤ b*(T-z.1) := mul_nonneg hb.1 (sub_nonneg.mpr hz.1.2)
  refine ⟨⟨?_,?_⟩,mem_univ _⟩
  · change 0 < T/2+b*(z.1-T/2)
    rw [show T/2+b*(z.1-T/2) = (1-b)*(T/2)+b*z.1 by ring]
    exact add_pos_of_pos_of_nonneg h₀ h₁
  · change T/2+b*(z.1-T/2) < T
    apply sub_pos.mp
    rw [show T-(T/2+b*(z.1-T/2)) = (1-b)*(T/2)+b*(T-z.1) by ring]
    exact add_pos_of_pos_of_nonneg h₀ h₂

private theorem towardSlabInterior_smooth (T : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (towardSlabInterior T n) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd

private theorem towardSlabInterior_tendsto (T : ℝ) (z : SpaceTime) :
    Tendsto (fun n => towardSlabInterior T n z) atTop (𝓝 z) := by
  have h : Tendsto (fun n => T/2+interiorTimeScale n*(z.1-T/2)) atTop
      (𝓝 (T/2+1*(z.1-T/2))) :=
    tendsto_const_nhds.add (interiorTimeScale_tendsto.mul_const (z.1-T/2))
  rw [show T/2+1*(z.1-T/2) = z.1 by ring] at h
  exact h.prodMk_nhds tendsto_const_nhds

private theorem timePartial_towardSlabInterior {T : ℝ} (n : ℕ)
    {A : SpaceTime → Op} (hA : ContDiffOn ℝ ∞ A (Ioo 0 T ×ˢ (univ : Set Space)))
    {z : SpaceTime} (hz : towardSlabInterior T n z ∈ Ioo 0 T ×ˢ (univ : Set Space)) :
    directional dt (A ∘ towardSlabInterior T n) z =
      interiorTimeScale n • directional dt A (towardSlabInterior T n z) := by
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  let r (s : ℝ) := T/2+interiorTimeScale n*(s-T/2)
  have hr : HasDerivAt r (interiorTimeScale n) z.1 := by
    have h := (((hasDerivAt_id z.1).sub_const (T/2)).const_mul (interiorTimeScale n)).const_add (T/2)
    simpa only [r,id_eq,mul_one] using h
  have hS := hasDerivAt_timeSlice (z := towardSlabInterior T n z)
    ((hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
  have hs : HasDerivAt (fun t => A (t,z.2)) (directional dt A (towardSlabInterior T n z))
      (r z.1) := hS
  have hK : ContDiffAt ℝ ∞ (A ∘ towardSlabInterior T n) z :=
    (hA.contDiffAt (hO.mem_nhds hz)).comp z (towardSlabInterior_smooth T n).contDiffAt
  have hF := hasDerivAt_timeSlice (z := z) (hK.differentiableAt (by simp))
  exact hF.unique (by
    simpa only [Function.comp_def,towardSlabInterior,r] using hs.scomp z.1 hr)

set_option maxHeartbeats 16000000 in
theorem exists_timeSpatialCoefficient_graph_on_closedSlab {T C D : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (A : SpaceTime → Op)
    (hA : ContDiffOn ℝ ∞ A (Ioo 0 T ×ˢ (univ : Set Space)))
    (hCont : ContinuousOn A (Icc 0 T ×ˢ (univ : Set Space)))
    (hAb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖A z‖ ≤ C)
    (hDb : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), ‖directional dt A z‖ ≤ D)
    (u : H1 (E := H) T) :
    ∃ w : H1 (E := H) T,
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (w : Graph T H).fst t x = A (t,x) ((u : Graph T H).fst t x)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (w : Graph T H).snd t x = directional dt A (t,x) ((u : Graph T H).fst t x)+
          A (t,x) ((u : Graph T H).snd t x)) ∧
      (∀ t : Icc 0 T, ∀ᵐ x ∂(volume : Measure Space), trace hT w t x = A (t,x) (trace hT u t x)) := by
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  let J := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let B := directional dt A
  let Aₙ (n : ℕ) := A ∘ towardSlabInterior T n
  let Bₙ (n : ℕ) := directional dt (Aₙ n)
  let Oₙ (n : ℕ) := (towardSlabInterior T n) ⁻¹' O
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOₙ (n : ℕ) : IsOpen (Oₙ n) := hO.preimage (towardSlabInterior_smooth T n).continuous
  have hJO (n : ℕ) : J ⊆ Oₙ n := towardSlabInterior_mapsTo hT n
  have hSm (n : ℕ) : ContDiffOn ℝ ∞ (Aₙ n) (Oₙ n) :=
    hA.comp (towardSlabInterior_smooth T n).contDiffOn (fun _ hz => hz)
  have hSub : O ⊆ J := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hAₙ (n : ℕ) (z : SpaceTime) (hz : z ∈ J) : ‖Aₙ n z‖ ≤ C :=
    hAb _ (hSub (hJO n hz))
  have hBₙ (n : ℕ) (z : SpaceTime) (hz : z ∈ J) : ‖Bₙ n z‖ ≤ D := by
    have h := interiorTimeScale_bounds n
    rw [show Bₙ n z = interiorTimeScale n • B (towardSlabInterior T n z) from
      timePartial_towardSlabInterior n hA (hJO n hz),norm_smul,Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2.le).trans (hDb _ (hJO n hz))
  have hAₗ (z : SpaceTime) (hz : z ∈ J) :
      Tendsto (fun n => Aₙ n z) atTop (𝓝 (A z)) := by
    have hc : Tendsto A (𝓝[J] z) (𝓝 (A z)) := hCont z hz
    exact hc.comp (tendsto_nhdsWithin_iff.mpr
      ⟨towardSlabInterior_tendsto T z,Eventually.of_forall fun n => hSub (hJO n hz)⟩)
  have hBₗ (z : SpaceTime) (hz : z ∈ O) :
      Tendsto (fun n => Bₙ n z) atTop (𝓝 (B z)) := by
    have hc : Tendsto B (𝓝[O] z) (𝓝 (B z)) := (directional_contDiffOn hO dt hA).continuousOn z hz
    have h := hc.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨towardSlabInterior_tendsto T z,Eventually.of_forall fun n => hJO n (hSub hz)⟩)
    have hLim := interiorTimeScale_tendsto.smul h
    rw [one_smul] at hLim
    exact hLim.congr' (Eventually.of_forall fun n =>
      (timePartial_towardSlabInterior n hA (hJO n (hSub hz))).symm)
  have hτO : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := ae_timeInterior T
  have hτJ : ∀ᵐ t ∂τ, t ∈ Icc 0 T := hτO.mono fun _ ht => Ioo_subset_Icc_self ht
  have hμO : ∀ᵐ z ∂μ, z ∈ O := ae_on_time_cylinder measurableSet_Ioo hτO
  have hμJ : ∀ᵐ z ∂μ, z ∈ J := hμO.mono fun _ hz => hSub hz
  have hMemJ {F : SpaceTime → Op} {K : ℝ} (hF : ContinuousOn F J)
      (hFK : ∀ z ∈ J, ‖F z‖ ≤ K) : MemLp F ⊤ μ :=
    memLp_top_of_bound (continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Icc hτJ hF) K
      (hμJ.mono hFK)
  have hM := hMemJ hCont hAb
  have hN : MemLp B ⊤ μ := memLp_top_of_bound
    (continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Ioo hτO
      (directional_contDiffOn hO dt hA).continuousOn) D (hμO.mono hDb)
  have hMₙ (n : ℕ) := hMemJ ((hSm n).continuousOn.mono (hJO n)) (hAₙ n)
  have hNₙ (n : ℕ) := hMemJ
    ((directional_contDiffOn (hOₙ n) dt (hSm n)).continuousOn.mono (hJO n)) (hBₙ n)
  let U : Graph T H := u
  let f := acousticTimeMultiplier hM U.fst
  let g := acousticTimeMultiplier hN U.fst+acousticTimeMultiplier hM U.snd
  let fₙ (n : ℕ) := acousticTimeMultiplier (hMₙ n) U.fst
  let gₙ (n : ℕ) := acousticTimeMultiplier (hNₙ n) U.fst+acousticTimeMultiplier (hMₙ n) U.snd
  have hMulA (v : TimeL2 T H) :
      Tendsto (fun n => acousticTimeMultiplier (hMₙ n) v) atTop (𝓝 (acousticTimeMultiplier hM v)) :=
    tendsto_acousticTimeMultiplier hMₙ hM hC (fun n => hμJ.mono (hAₙ n))
      (hμJ.mono hAb) (hμJ.mono hAₗ) v
  have hMulB := tendsto_acousticTimeMultiplier hNₙ hN hD (fun n => hμJ.mono (hBₙ n))
    (hμO.mono hDb) (hμO.mono hBₗ) U.fst
  have hF : Tendsto fₙ atTop (𝓝 f) := hMulA U.fst
  have hG : Tendsto gₙ atTop (𝓝 g) := hMulB.add (hMulA U.snd)
  have hStage (n : ℕ) := exists_timeSpatialCoefficient_graph_of_firstBound hT hD
    (hOₙ n) (hJO n) (Aₙ n) (hSm n) (hAₙ n) (hBₙ n) u
  choose wₙ hW using hStage
  have hVal (n : ℕ) : (wₙ n : Graph T H).fst = fₙ n := by
    apply Lp.ext
    filter_upwards [(hW n).1,acousticTimeMultiplier_ae (hMₙ n) U.fst] with t ht hs
    apply Lp.ext
    exact EventuallyEq.trans ht (EventuallyEq.symm hs)
  have hDeriv (n : ℕ) : (wₙ n : Graph T H).snd = gₙ n := by
    let b := acousticTimeMultiplier (hNₙ n) U.fst
    let a := acousticTimeMultiplier (hMₙ n) U.snd
    apply Lp.ext
    filter_upwards [(hW n).2.1,Lp.coeFn_add b a,acousticTimeMultiplier_ae (hNₙ n) U.fst,
      acousticTimeMultiplier_ae (hMₙ n) U.snd] with t ht he hb ha
    change (wₙ n : Graph T H).snd t = (b+a) t
    rw [he]
    apply Lp.ext
    filter_upwards [ht,Lp.coeFn_add (b t) (a t),hb,ha] with x hx he' hb' ha'
    exact hx.trans ((he'.trans (congrArg₂ (·+·) hb' ha')).symm)
  let Z : Graph T H := WithLp.toLp 2 (f,g)
  have hGraph : Tendsto (fun n => (wₙ n : Graph T H)) atTop (𝓝 Z) := by
    have h := ((WithLp.prod_continuous_toLp 2 _ _).tendsto (f,g)).comp (hF.prodMk_nhds hG)
    apply h.congr
    intro n
    apply WithLp.ofLp_injective 2
    exact Prod.ext (hVal n).symm (hDeriv n).symm
  have hClosed : IsClosed (H1 (E := H) T : Set (Graph T H)) :=
    (smoothGraph (E := H) T).range.isClosed_topologicalClosure
  let w : H1 (E := H) T := ⟨Z,hClosed.mem_of_tendsto hGraph
    (Eventually.of_forall fun n => (wₙ n).property)⟩
  refine ⟨w,acousticTimeMultiplier_ae hM U.fst,?_,?_⟩
  · filter_upwards [Lp.coeFn_add (acousticTimeMultiplier hN U.fst) (acousticTimeMultiplier hM U.snd),
      acousticTimeMultiplier_ae hN U.fst,acousticTimeMultiplier_ae hM U.snd] with t ht hb ha
    change g t = _ at ht
    change ∀ᵐ x ∂(volume : Measure Space), g t x = _
    rw [ht]
    filter_upwards [Lp.coeFn_add (acousticTimeMultiplier hN U.fst t)
      (acousticTimeMultiplier hM U.snd t),hb,ha] with x hx hb' ha'
    exact hx.trans (congrArg₂ (·+·) hb' ha')
  · intro t
    have hMem {F : SpaceTime → Op} {K : ℝ} (hF : ContinuousOn F J)
        (hFk : ∀ z ∈ J, ‖F z‖ ≤ K) : MemLp (fun x => F (t,x)) ⊤ (volume : Measure Space) := by
      have hx := hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x (_ : x ∈ univ) => show ((t:ℝ),x) ∈ J from ⟨t.2,mem_univ x⟩)
      exact memLp_top_of_bound (continuousOn_univ.mp hx).aestronglyMeasurable K
        (Eventually.of_forall fun x => hFk (t,x) ⟨t.2,mem_univ x⟩)
    have hB := hMem hCont hAb
    have hA' (n : ℕ) := hMem ((hSm n).continuousOn.mono (hJO n)) (hAₙ n)
    have hLimit := tendsto_boundedL2Multiplier_of_ae hA' hB hC
      (fun n => Eventually.of_forall fun x => hAₙ n (t,x) ⟨t.2,mem_univ x⟩)
      (Eventually.of_forall fun x => hAb (t,x) ⟨t.2,mem_univ x⟩)
      (Eventually.of_forall fun x => hAₗ (t,x) ⟨t.2,mem_univ x⟩) (trace hT u t)
    have hTrace (n : ℕ) : trace hT (wₙ n) t = boundedL2Multiplier (hA' n) (trace hT u t) := by
      apply Lp.ext
      exact EventuallyEq.trans ((hW n).2.2 t)
        (EventuallyEq.symm (boundedL2Multiplier_ae (hA' n) (trace hT u t)))
    have hConv : Tendsto wₙ atTop (𝓝 w) := tendsto_subtype_rng.mpr hGraph
    have hCL : Continuous (fun a : H1 (E := H) T => trace hT a t) :=
      (continuous_eval_const t).comp (trace hT).continuous
    have he := tendsto_nhds_unique ((hCL.tendsto w).comp hConv)
      (hLimit.congr' (Eventually.of_forall fun n => (hTrace n).symm))
    change trace hT w t = _ at he
    rw [he]
    exact boundedL2Multiplier_ae _ _

end ChaplyginBlowup.TimeSobolev
