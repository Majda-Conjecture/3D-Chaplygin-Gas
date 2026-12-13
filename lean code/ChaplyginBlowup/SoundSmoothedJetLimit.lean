import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.SoundBoundedMollifier
import ChaplyginBlowup.SpatialMollifierError
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Uniform limits of the physical representatives of the Friedrichs jets. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ContDiff

namespace ChaplyginBlowup.Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

theorem tendsto_smoothed_soundJet (W : ℕ → List (Fin 3) → C(I,L²))
    (V : List (Fin 3) → C(I,L²))
    (hW : ∀ l, Tendsto (fun n => W n l) atTop (𝓝 (V l)))
    (hD : ∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i :: l) t))
    (l : List (Fin 3)) :
    Tendsto (fun n : ℕ => (⟨fun t => spatialMollifier n (W n l t),
      (spatialMollifier n).continuous.comp (W n l).continuous⟩ : C(I,L²))) atTop (𝓝 (V l)) := by
  let Q (n : ℕ) : C(I,L²) := ⟨fun t => spatialMollifier n (W n l t),
    (spatialMollifier n).continuous.comp (W n l).continuous⟩
  let A := ∑ i : Fin 3, ‖V (i :: l)‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  change Tendsto Q atTop (𝓝 (V l))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hBound (n : ℕ) : ‖Q n-V l‖ ≤ ‖W n l-V l‖+smoothingRadius n*A := by
    apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (mul_nonneg
      (smoothingRadius_pos n).le hA))).mpr
    intro t
    let J : L² →L[ℝ] L² := spatialMollifier n
    change ‖J (W n l t)-V l t‖ ≤ _
    rw [show J (W n l t)-V l t = J (W n l t-V l t)+(J (V l t)-V l t) by
      rw [map_sub]; abel]
    have h1 : ‖J (W n l t-V l t)‖ ≤ ‖W n l-V l‖ :=
      ((J.le_of_opNorm_le (spatialMollifier_norm_le n) _).trans_eq (one_mul _)).trans
        ((W n l-V l).norm_coe_le_norm t)
    have h2 : ‖J (V l t)-V l t‖ ≤ smoothingRadius n*A :=
      (spatialMollifier_error_le n (V l t) (fun i => V (i :: l) t) (hD t l)).trans
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => (V (i :: l)).norm_coe_le_norm t)
          (smoothingRadius_pos n).le)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hLim : Tendsto (fun n => ‖W n l-V l‖+smoothingRadius n*A) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hW l)).add (smoothingRadius_zero.mul_const A)
  exact squeeze_zero (fun _ => norm_nonneg _) hBound hLim

set_option maxHeartbeats 3500000 in
theorem exists_uniform_soundJet_representatives
    (U : ℕ → List Space → C(I,L²))
    (hU : ∀ n t l e, IsSpatialWeakDerivative e (U n l t) (U n (e :: l) t))
    (V : List (Fin 3) → C(I,L²))
    (hV : ∀ l, Tendsto (fun n => U n (l.map axis)) atTop (𝓝 (V l)))
    (hD : ∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i :: l) t)) :
    let F (n : ℕ) (l : List (Fin 3)) : C(I,Cᵇ) :=
      ⟨fun t => soundBoundedMollifier n (U n (l.map axis) t),
        (soundBoundedMollifier n).continuous.comp (U n (l.map axis)).continuous⟩
    ∃ Z : List (Fin 3) → C(I,Cᵇ),
      (∀ l, Tendsto (fun n => F n l) atTop (𝓝 (Z l))) ∧
      ∀ t l, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t := by
  intro F
  obtain ⟨C,hC,hSob⟩ := exists_weakHilbert_wordEssSupBound (K := AcousticFibre)
  let Q (n : ℕ) (l : List (Fin 3)) : C(I,L²) := ⟨fun t =>
    spatialMollifier n (U n (l.map axis) t),
    (spatialMollifier n).continuous.comp (U n (l.map axis)).continuous⟩
  have hQ (l : List (Fin 3)) : Tendsto (fun n => Q n l) atTop (𝓝 (V l)) :=
    tendsto_smoothed_soundJet (fun n l => U n (l.map axis)) V hV hD l
  let D (n : ℕ) (l : List (Fin 3)) := ‖Q n l - V l‖
  have h0 (l : List (Fin 3)) : Tendsto (fun n => D n l) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hQ l)
  let E (l : List (Fin 3)) (n : ℕ) :=
    C*∑ i : Fin 3, (D n l+2*D n (i :: l)+D n (i :: i :: l))
  have hE (l : List (Fin 3)) : Tendsto (E l) atTop (𝓝 0) := by
    have hi (i : Fin 3) : Tendsto
        (fun n => D n l+2*D n (i :: l)+D n (i :: i :: l)) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using
        ((h0 l).add ((h0 (i :: l)).const_mul 2)).add (h0 (i :: i :: l))
    simpa only [E,Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => hi i).const_mul C
  have hDist (m n : ℕ) (l : List (Fin 3)) : ‖F m l-F n l‖ ≤ E l m+E l n := by
    have hD₀ (k : ℕ) (j : List (Fin 3)) : 0 ≤ D k j := norm_nonneg (Q k j-V j)
    have hE₀ (k : ℕ) : 0 ≤ E l k := mul_nonneg hC.le
      (Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg (hD₀ k l)
        (mul_nonneg (by norm_num) (hD₀ k (i::l)))) (hD₀ k (i::i::l)))
    have hNon := add_nonneg (hE₀ m) (hE₀ n)
    apply (ContinuousMap.norm_le _ hNon).mpr
    intro t
    apply (BoundedContinuousFunction.norm_le hNon).mpr
    let v (k : ℕ) (j : List Space) : L² := spatialMollifier k (U k j t)
    let d (j : List Space) : L² := v m j-v n j
    let g : Cᵇ := F m l t-F n l t
    have hV (k : ℕ) (j : List Space) (e : Space) : IsSpatialWeakDerivative e (v k j) (v k (e::j)) :=
      (hU k t j e).spatialTranslationAverage _ _ _
    have hWeak (j : List Space) (e : Space) : IsSpatialWeakDerivative e (d j) (d (e::j)) :=
      (hV m j e).sub (hV n j e)
    let k := (l.map axis).length+2
    let S := C*∑ i : Fin 3,
      (‖d (l.map axis)‖+2*‖d (axis i::l.map axis)‖+‖d (axis i::axis i::l.map axis)‖)
    have hAE : (d (l.map axis) : Space → AcousticFibre) =ᵐ[volume] g := by
      refine (Lp.coeFn_sub (v m (l.map axis)) (v n (l.map axis))).trans ?_
      exact (soundBoundedMollifier_ae m (U m (l.map axis) t)).sub
        (soundBoundedMollifier_ae n (U n (l.map axis) t))
    have hBound : ∀ x, ‖g x‖ ≤ S := by
      have hEss := (hSob d k (fun j _ e => hWeak j e) (l.map axis) le_rfl).1
      have he : (fun x : Space => max ‖g x‖ S) =ᵐ[volume] (fun _ => S) := by
        filter_upwards [hAE,hEss] with x hx h
        change ‖d (l.map axis) x‖ ≤ S at h
        rw [hx] at h
        exact max_eq_right h
      have he' := (Continuous.ae_eq_iff_eq (volume : Measure Space)
        (Continuous.max g.continuous.norm continuous_const) continuous_const).mp he
      exact fun x => le_max_left _ _ |>.trans_eq (congrFun he' x)
    have hNorm (j : List (Fin 3)) : ‖d (j.map axis)‖ ≤ D m j+D n j := by
      change ‖Q m j t-Q n j t‖ ≤ _
      exact (norm_sub_le_norm_sub_add_norm_sub (Q m j t) (V j t) (Q n j t)).trans
        (add_le_add ((Q m j-V j).norm_coe_le_norm t)
          (by rw [norm_sub_rev]; exact (Q n j-V j).norm_coe_le_norm t))
    have hSum : S ≤ E l m+E l n := by
      calc
        _ ≤ C*∑ i : Fin 3, ((D m l+D n l)+2*(D m (i::l)+D n (i::l))+
            (D m (i::i::l)+D n (i::i::l))) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Finset.sum_le_sum
          intro i _
          exact add_le_add (add_le_add (hNorm l) (mul_le_mul_of_nonneg_left (hNorm (i::l)) (by norm_num)))
            (hNorm (i::i::l))
        _ = _ := by
          simp only [E,← Finset.sum_add_distrib,← mul_add]
          congr 1
          exact Finset.sum_congr rfl (fun i _ => by ring)
    exact fun x => (hBound x).trans hSum
  have hExists (l : List (Fin 3)) : ∃ Z : C(I,Cᵇ),
      Tendsto (fun n => F n l) atTop (𝓝 Z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 (hE l)).2 (ε/2) (half_pos hε))
    refine ⟨N,fun m hm n hn => ?_⟩
    exact (dist_eq_norm (F m l) (F n l)).trans_lt
      ((hDist m n l).trans_lt ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε)))
  choose Z hZ using hExists
  refine ⟨Z,hZ,fun t l => ?_⟩
  have hQV : Tendsto (fun n => Q n l t) atTop (𝓝 (V l t)) :=
    ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (V l)).comp (hQ l)
  obtain ⟨k,hk,hkV⟩ := (tendstoInMeasure_of_tendsto_Lp hQV).exists_seq_tendsto_ae
  have hAE : ∀ᵐ x ∂(volume : Measure Space), ∀ n, Q n l t x = F n l t x :=
    ae_all_iff.2 fun n => soundBoundedMollifier_ae n (U n (l.map axis) t)
  filter_upwards [hkV,hAE] with x hx hEq
  have hF := ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto (Z l t)).comp
    (((ContinuousMap.evalCLM ℝ t).continuous.tendsto (Z l)).comp (hZ l))
  exact tendsto_nhds_unique (hx.congr fun n => hEq (k n)) (hF.comp hk.tendsto_atTop)

end ChaplyginBlowup.Acoustic
