import ChaplyginBlowup.WeakFourierDerivatives
import ChaplyginBlowup.TimeSobolevTrace

/-! The integer-order physical Fourier trace is continuous whenever
the true finite spatial derivative traces are continuous. -/

noncomputable section

open Set Filter MeasureTheory FourierTransform
open scoped FourierTransform Topology

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

set_option maxHeartbeats 8800000 in
theorem exists_weightedTransform_trace_of_weakCoordinateJets {T : ℝ} (m : ℕ)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => U l t)) :
    ∃ G : Trace T SpatialL2, ∀ t : Icc (0:ℝ) T,
      IsWeightedTransform m (U [] t) (G t) ∧
      ‖G t‖^2 = ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
        ∑ I : Fin k → Fin 3, ‖U (List.ofFn (fun j => axis (I j))) t‖^2 := by
  let A := Icc (0:ℝ) T
  choose Y hY hNorm using fun t : A =>
    exists_weightedTransform_of_weakCoordinateJets m (fun l => U l t) (hU t)
  let Q (t s : A) :=
    ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
      ∑ I : Fin k → Fin 3, ‖U (List.ofFn (fun j => axis (I j))) t-
        U (List.ofFn (fun j => axis (I j))) s‖^2
  have hDiff (t s : A) : ‖Y t-Y s‖^2 = Q t s := by
    let V (l : List Space) := U l t-U l s
    have hV : HasSpatialWeakDerivativesTo m V := fun l e hl => (hU t l e hl).sub (hU s l e hl)
    obtain ⟨W,hW,hWn⟩ := exists_weightedTransform_of_weakCoordinateJets m V hV
    have hF : 𝓕 (V []) = 𝓕 (U [] t)-𝓕 (U [] s) := (fourierCLM ℂ SpatialL2).map_sub _ _
    have hRep : IsWeightedTransform m (V []) (Y t-Y s) := by
      rw [IsWeightedTransform,hF]
      filter_upwards [hY t,hY s,Lp.coeFn_sub (Y t) (Y s),
        Lp.coeFn_sub (𝓕 (U [] t)) (𝓕 (U [] s))] with x h₁ h₂ h₃ h₄
      rw [h₃,h₄]
      change Y t x-Y s x = weight m x • ((𝓕 (U [] t)) x-(𝓕 (U [] s)) x)
      rw [h₁,h₂,smul_sub]
    have hW' : W = Y t-Y s :=
      Lp.ext (Filter.EventuallyEq.trans hW (Filter.EventuallyEq.symm hRep))
    rw [hW'] at hWn
    exact hWn
  have hC : Continuous Y := by
    refine continuous_iff_continuousAt.mpr fun s =>
      tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hc : Continuous (fun t => Q t s) := by
      unfold Q
      apply continuous_finsetSum
      intro k _
      apply continuous_const.mul
      apply continuous_finsetSum
      intro I _
      exact (((U (List.ofFn (fun j => axis (I j)))).continuous.sub continuous_const).norm).pow 2
    have hZero : Q s s = 0 := by simp [Q]
    have ht : Tendsto (fun t => ‖Y t-Y s‖^2) (𝓝 s) (𝓝 0) := by
      rw [show (fun t => ‖Y t-Y s‖^2) = fun t => Q t s from funext fun t => hDiff t s]
      simpa only [hZero] using hc.tendsto s
    have h := (Real.continuous_sqrt.tendsto 0).comp ht
    change Tendsto (fun t => Real.sqrt (‖Y t-Y s‖^2)) (𝓝 s) (𝓝 (Real.sqrt 0)) at h
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h
  exact ⟨⟨Y,hC⟩,fun t => ⟨hY t,hNorm t⟩⟩

set_option maxHeartbeats 6600000 in
/-- A uniform bound on every coordinate word gives the physical Hᵐ
trace with a fixed exponential cost in the integer order. -/
theorem exists_weightedTransform_trace_norm_le_of_weakWords {T M : ℝ} (hM : 0 ≤ M) (m : ℕ)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hBound : ∀ k ≤ m, ∀ (I : Fin k → Fin 3) (t : Icc (0:ℝ) T),
      ‖U (List.ofFn (fun j => axis (I j))) t‖ ≤ M) :
    ∃ G : Trace T SpatialL2, ‖G‖ ≤ (2:ℝ)^m*M ∧
      ∀ t : Icc (0:ℝ) T, IsWeightedTransform m (U [] t) (G t) := by
  obtain ⟨G,hG⟩ := exists_weightedTransform_trace_of_weakCoordinateJets m U hU
  have hNonneg : 0 ≤ (2:ℝ)^m*M := by positivity
  refine ⟨G,(ContinuousMap.norm_le _ hNonneg).mpr ?_,fun t => (hG t).1⟩
  intro t
  have hSum : ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(3:ℝ)^k = (4:ℝ)^m := by
    have h := add_pow (3:ℝ) 1 m
    simpa only [show (3:ℝ)+1 = 4 by norm_num,one_pow,mul_one,one_mul,mul_comm] using h.symm
  have hSq : ‖G t‖^2 ≤ ((2:ℝ)^m*M)^2 := by
    rw [(hG t).2]
    calc
      _ ≤ ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*((3:ℝ)^k*M^2) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          _ ≤ ∑ _I : Fin k → Fin 3, M^2 := Finset.sum_le_sum fun I _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hBound k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) I t) 2
          _ = _ := by
            simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
              Nat.cast_pow,Nat.cast_ofNat]
      _ = (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*(3:ℝ)^k)*M^2 := by
        simp only [Finset.sum_mul,mul_assoc]
      _ = _ := by
        have hFour : (4:ℝ)^m = (2:ℝ)^(m*2) := by
          rw [Nat.mul_comm m 2,pow_mul]
          norm_num
        rw [hSum,hFour,pow_mul,mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) hNonneg).mp hSq

end ChaplyginBlowup.Sobolev
