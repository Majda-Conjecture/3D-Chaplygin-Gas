import ChaplyginBlowup.SmoothSlabOperator
import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.TimeOperatorTrace

/-! A smooth space-dependent coefficient acts on the actual time
Sobolev graph, including its two endpoint traces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.TimeSobolev

open ChaplyginBlowup.Acoustic

local notation "L²c" => HilbertSpatialL2 ℂ

set_option maxHeartbeats 3400000 in
private theorem exists_timeOperatorProduct_trace_derivative {T : ℝ} (hT : 0 < T)
    (P Q : ℝ → L²c →L[ℝ] L²c) (hP : ContinuousOn P (Icc 0 T)) (hQ : ContinuousOn Q (Icc 0 T))
    (hPQ : ∀ t ∈ Ioo 0 T, HasDerivAt P (Q t) t) (u : H1 (E := L²c) T) :
    ∃ w : H1 (E := L²c) T,
      (∀ᵐ t ∂timeMeasure T, (w : Graph T L²c).fst t = P t ((u : Graph T L²c).fst t)) ∧
      (∀ᵐ t ∂timeMeasure T, (w : Graph T L²c).snd t =
        Q t ((u : Graph T L²c).fst t)+P t ((u : Graph T L²c).snd t)) ∧
      ∀ t : Icc 0 T, trace hT w t = P t (trace hT u t) := by
  have hOp := exists_timeOperator_action (T := T) P hP
  rcases hOp with ⟨M,hM⟩
  have hDerOp := exists_timeOperator_action (T := T) Q hQ
  rcases hDerOp with ⟨N,hN⟩
  let U : Graph T L²c := u
  let W : Graph T L²c := timeOperatorProductGraph M N U
  have hW : W ∈ H1 (E := L²c) T :=
    timeOperatorProductGraph_mem_H1 hT P Q hP hQ hPQ M N hM hN u.property
  let w : H1 (E := L²c) T := ⟨W,hW⟩
  have hVal : ∀ᵐ t ∂timeMeasure T, (w : Graph T L²c).fst t = P t (U.fst t) := by
    change (W.fst : ℝ → L²c) =ᵐ[timeMeasure T] fun t => P t (U.fst t)
    rw [show W.fst = M U.fst from timeOperatorProductGraph_fst M N U]
    exact hM U.fst
  refine ⟨w,hVal,?_,trace_eq_timeOperator_apply hT P hP u w hVal⟩
  change ∀ᵐ t ∂timeMeasure T, W.snd t = Q t (U.fst t)+P t (U.snd t)
  rw [show W.snd = N U.fst+M U.snd from timeOperatorProductGraph_snd M N U]
  filter_upwards [Lp.coeFn_add (N U.fst) (M U.snd),hN U.fst,hM U.snd] with t hAdd hn hm
  exact hAdd.trans (congrArg₂ (·+·) hn hm)

set_option maxHeartbeats 4700000 in
/-- A smooth multiplier acts on the complex acoustic time graph with
the usual product rule and the actual endpoint trace. -/
theorem exists_timeSpatialCoefficient_graph
    {T C D K : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (A : SpaceTime → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A O)
    (hAb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖A z‖ ≤ C)
    (hDb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖directional (1,0) A z‖ ≤ D)
    (hKb : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space),
      ‖directional (1,0) (directional (1,0) A) z‖ ≤ K)
    (u : H1 (E := L²c) T) :
    ∃ w : H1 (E := L²c) T,
      (∀ᵐ t ∂timeMeasure T, (fun a => (w : Graph T L²c).fst t a) =ᵐ[volume]
        fun a => A (t,a) ((u : Graph T L²c).fst t a)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun a => (w : Graph T L²c).snd t a) =ᵐ[volume]
        fun a => directional (1,0) A (t,a) ((u : Graph T L²c).fst t a)+
          A (t,a) ((u : Graph T L²c).snd t a)) ∧
      ∀ t : Icc 0 T, (trace hT w t : Space → ℂ) =ᵐ[volume] fun a => A (t,a) (trace hT u t a) := by
  have hSpatial := Acoustic.exists_spatialOperators_from_smooth_field
    (T := T) (E := ℂ) (F := ℂ) (A := A) hC hD hK hO hSlab hA hAb hDb hKb
  rcases hSpatial with ⟨P,Q,hP,hQ,hPQ,_,hRep⟩
  have hProd := exists_timeOperatorProduct_trace_derivative hT P Q hP hQ hPQ u
  rcases hProd with ⟨w,hVal,hDer,hTrace⟩
  let U : Graph T L²c := u
  let W : Graph T L²c := w
  have hTime : ∀ᵐ s ∂timeMeasure T, s ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))).mono
      (fun _ h => Ioc_subset_Icc_self h)
  refine ⟨w,?_,?_,?_⟩
  · filter_upwards [hTime,hVal] with t ht he
    change (W.fst t : Space → ℂ) =ᵐ[volume] fun x => A (t,x) (U.fst t x)
    rw [show W.fst t = P t (U.fst t) from he]
    exact (hRep t ht (U.fst t)).mono fun _ h => h.1
  · filter_upwards [hTime,hDer] with t ht he
    change (W.snd t : Space → ℂ) =ᵐ[volume]
      fun a => directional (1,0) A (t,a) (U.fst t a)+A (t,a) (U.snd t a)
    rw [show W.snd t = Q t (U.fst t)+P t (U.snd t) from he]
    filter_upwards [Lp.coeFn_add (Q t (U.fst t)) (P t (U.snd t)),
      hRep t ht (U.fst t),hRep t ht (U.snd t)] with x hAdd hV hD
    exact hAdd.trans (congrArg₂ (·+·) hV.2 hD.1)
  · intro t
    rw [hTrace t]
    exact (hRep t t.2 (trace hT u t)).mono fun _ h => h.1

set_option maxHeartbeats 2500000 in
theorem graphProjection_sum_ae {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {T : ℝ} (u : ι → H1 (E := HilbertSpatialL2 K) T)
    (P : Graph T (HilbertSpatialL2 K) →L[ℝ] TimeL2 T (HilbertSpatialL2 K)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      P ((∑ i, u i : H1 (E := HilbertSpatialL2 K) T) : Graph T (HilbertSpatialL2 K)) t x =
        ∑ i, P (u i : Graph T (HilbertSpatialL2 K)) t x := by
  let H := HilbertSpatialL2 K
  let S := H1 (E := H) T
  let L := P.comp S.subtypeL
  have he : L (∑ i, u i) = ∑ i, L (u i) := map_sum L _ _
  change ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
    L (∑ i, u i) t x = ∑ i, L (u i) t x
  have hTime : ∀ᵐ t ∂timeMeasure T, L (∑ i, u i) t = ∑ i, L (u i) t := by
    change ((L (∑ i, u i) : TimeL2 T H) : ℝ → H) =ᵐ[timeMeasure T] (fun t => ∑ i, L (u i) t)
    rw [he]
    exact Lp.coeFn_fun_finsetSum Finset.univ (fun i => L (u i))
  filter_upwards [hTime] with t ht
  have hSpace : ∀ᵐ x ∂(volume : Measure Space),
      (∑ i, L (u i) t : H) x = ∑ i, L (u i) t x :=
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => L (u i) t)
  exact hSpace.mono fun x hx => (congrArg (fun z : H => z x) ht).trans hx

theorem graphValue_sum_ae {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {T : ℝ} (u : ι → H1 (E := HilbertSpatialL2 K) T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      ((∑ i, u i : H1 (E := HilbertSpatialL2 K) T) : Graph T (HilbertSpatialL2 K)).fst t x =
        ∑ i, (u i : Graph T (HilbertSpatialL2 K)).fst t x :=
  graphProjection_sum_ae u (WithLp.fstL 2 ℝ _ _)

theorem graphDerivative_sum_ae {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {T : ℝ} (u : ι → H1 (E := HilbertSpatialL2 K) T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      ((∑ i, u i : H1 (E := HilbertSpatialL2 K) T) : Graph T (HilbertSpatialL2 K)).snd t x =
        ∑ i, (u i : Graph T (HilbertSpatialL2 K)).snd t x :=
  graphProjection_sum_ae u (WithLp.sndL 2 ℝ _ _)

end ChaplyginBlowup.TimeSobolev
