import ChaplyginBlowup.SymmetricSlabBaseCauchy
import ChaplyginBlowup.SpatialWeakDerivativeLimit
import ChaplyginBlowup.TimeTraceDerivativeLimit

/-! A single strong solution and all its continuous spatial derivative
traces are obtained from the same regularized physical trajectories. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 10600000 in
theorem exists_regularised_strong_solution {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (S : SymmetricSlabCoefficients T K) (F : ℝ → L²) (hF : ContinuousOn F (Icc 0 T))
    (U : ℕ → List Space → ℝ → L²) (x : List Space → L²)
    (hIni : ∀ i, IsSpatialWeakDerivative (axis i) (x []) (x [axis i]))
    (h₀ : ∀ n l, U n l 0 = spatialMollifier n (x l))
    (hU : ∀ n l, ContinuousOn (U n l) (Icc 0 T))
    (hW : ∀ n t, t ∈ Icc 0 T → ∀ l i, IsSpatialWeakDerivative (axis i) (U n l t) (U n (axis i::l) t))
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hN : ∀ n (l : List (Fin 3)) t, t ∈ Icc 0 T → ‖U n (l.map axis) t‖ ≤ B l.length) :
    let R (n : ℕ) (t : ℝ) (v : L²) := S.regularised ⊤ n t v + spatialMollifier n (F t)
    let P (n : ℕ) (t : ℝ) := (∑ i, S.principalOperator t i (U n [axis i] t)) + S.lower t (U n [] t) + F t
    (∀ n t, t ∈ Icc 0 T → HasDerivAt (U n []) (R n t (U n [] t)) t) →
    (∀ n k t, t ∈ Icc 0 T → ‖R n t (U k [] t)-P k t‖ ≤ smoothingRadius n*C) →
    let W (n : ℕ) (j : List (Fin 3)) : Trace T L² :=
      ⟨fun t => U n (j.map axis) t, continuousOn_iff_continuous_restrict.mp (hU n (j.map axis))⟩
    ∃ V : List (Fin 3) → Trace T L²,
      (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (V j))) ∧
      (∀ j, V j (leftEndpoint hT) = x (j.map axis)) ∧
      (∀ t j i, IsSpatialWeakDerivative (axis i) (V j t) (V (i::j) t)) ∧
      ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (V []))
        ((∑ i, S.principalOperator t i (V [i] t)) + S.lower t (V [] t) + F t) (Icc 0 T) t := by
  intro R P hD hScale W
  let I := Icc (0:ℝ) T
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hBase : CauchySeq (fun n => W n []) := by
    apply S.regularised_cauchy_in_time (C := C) (x []) (fun i => x [axis i]) hIni F
      (fun n => U n []) (fun n => h₀ n []) hD
    intro n m t ht
    change ‖R n t (U m [] t)-R m t (U m [] t)‖ ≤ _
    rw [show R n t (U m [] t)-R m t (U m [] t) =
      (R n t (U m [] t)-P m t)-(R m t (U m [] t)-P m t) by abel]
    exact ((norm_sub_le _ _).trans (add_le_add (hScale n m t ht) (hScale m m t ht))).trans_eq (by ring)
  have hWeak (n : ℕ) (t : I) (l : List (Fin 3)) (i : Fin 3) :
      IsSpatialWeakDerivative (axis i) (W n l t) (W n (i::l) t) :=
    hW n t t.property (l.map axis) i
  have hNorm (l : List (Fin 3)) : ∃ b : ℝ, 0 ≤ b ∧ ∀ n, ‖W n l‖ ≤ b := by
    refine ⟨B l.length,hB _,fun n => (ContinuousMap.norm_le _ (hB _)).2 ?_⟩
    exact fun t => hN n l t t.property
  obtain ⟨V,hV,hV₀,hWV⟩ := exists_continuous_spatialJet_limit W hWeak hNorm hBase (leftEndpoint hT)
    (fun j => x (j.map axis)) (fun n j => h₀ n (j.map axis))
  refine ⟨V,hV,hV₀,hWV,?_⟩
  let d (s : I) := (∑ i, S.principalOperator s i (V [i] s)) + S.lower s (V [] s) + F s
  have hd : Continuous d := by
    have hp (i : Fin 3) : Continuous (fun s : I => S.principalOperator s i (V [i] s)) :=
      (continuousOn_iff_continuous_restrict.mp (S.principalContinuous i)).clm_apply (V [i]).continuous
    have hb : Continuous (fun s : I => S.lower s (V [] s)) :=
      (continuousOn_iff_continuous_restrict.mp S.lowerContinuous).clm_apply (V []).continuous
    exact ((continuous_finsetSum _ fun i _ => hp i).add hb).add (continuousOn_iff_continuous_restrict.mp hF)
  let g (n : ℕ) (s : ℝ) := R n s (U n [] s)
  have hg (n : ℕ) : ContinuousOn (g n) (Icc 0 T) :=
    ((S.regularised_continuousOn ⊤ n).clm_apply (hU n [])).add
      ((spatialMollifier n).continuous.comp_continuousOn hF)
  have hV' (l : List (Fin 3)) (t : I) : Tendsto (fun n => U n (l.map axis) t) atTop (𝓝 (V l t)) :=
    ((ContinuousMap.evalCLM ℝ t).continuous.tendsto _).comp (hV l)
  have hD' (t : I) : Tendsto (fun n => g n t) atTop (𝓝 (d t)) := by
    have hPrincipal (i : Fin 3) : Tendsto (fun n => S.principalOperator t i (U n [axis i] t)) atTop
        (𝓝 (S.principalOperator t i (V [i] t))) :=
      ((S.principalOperator t i).continuous.tendsto _).comp (hV' [i] t)
    have hP : Tendsto (fun n => P n t) atTop (𝓝 (d t)) :=
      ((tendsto_finsetSum Finset.univ (fun i _ => hPrincipal i)).add
        (((S.lower t).continuous.tendsto _).comp (hV' [] t))).add tendsto_const_nhds
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hErr : Tendsto (fun n => ‖g n t-P n t‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hScale n n t t.property)
      simpa only [zero_mul] using smoothingRadius_zero.mul_const C
    have hBound (n : ℕ) : ‖g n t-d t‖ ≤ ‖g n t-P n t‖+‖P n t-d t‖ := by
      rw [show g n t-d t = (g n t-P n t)+(P n t-d t) by abel]
      exact norm_add_le _ _
    apply squeeze_zero (fun _ => norm_nonneg _) hBound
    simpa only [zero_add] using hErr.add (tendsto_iff_norm_sub_tendsto_zero.mp hP)
  obtain ⟨Q,hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  let M := (∑ i, |S.principalBound i| * B 1) + S.lowerBound*B 0 + Q
  have hPBound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖P n s‖ ≤ M := by
    have hA (i : Fin 3) : ‖S.principalOperator s i (U n [axis i] s)‖ ≤ |S.principalBound i| * B 1 :=
      ((S.principalOperator s i).le_opNorm _).trans
      (mul_le_mul ((S.principalNorm s hs i).trans (le_abs_self _)) (hN n [i] s hs) (norm_nonneg _) (abs_nonneg _))
    have hL : ‖S.lower s (U n [] s)‖ ≤ S.lowerBound*B 0 :=
      ((S.lower s).le_opNorm _).trans
      (mul_le_mul (S.lowerNorm s hs) (hN n [] s hs) (norm_nonneg _) S.lowerBoundNonneg)
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hA i)) hL))
      (hQ s hs))
  have hG (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖g n s‖ ≤ C+M := by
    have hr : smoothingRadius n ≤ 1 := by
      unfold smoothingRadius
      exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
    rw [show g n s = (g n s-P n s)+P n s by abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((hScale n n s hs).trans ((mul_le_mul_of_nonneg_right hr hC).trans_eq (one_mul C))) (hPBound n s hs))
  exact hasDerivWithinAt_trace_of_dominated_derivatives hT (fun n => U n []) g (V []) ⟨d,hd⟩
    (fun n t ht => (hD n t ht).hasDerivWithinAt) hg hG (hV' []) hD'

end ChaplyginBlowup.SymmetricSlabCoefficients
