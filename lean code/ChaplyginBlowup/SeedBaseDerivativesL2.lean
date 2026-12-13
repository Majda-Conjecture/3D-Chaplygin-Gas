import ChaplyginBlowup.SeedBaseFieldGevrey
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The Gevrey estimates of the actual compact base field in physical L².
Every derivative is supported in the same ball, uniformly in the seed parameter. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed

set_option maxHeartbeats 3000000 in
theorem seedBaseField_commonSupport (X : ℝ) :
    tsupport (seedBaseField X) ⊆ Metric.closedBall (0:Space) 2 := by
  let K := Metric.closedBall (0:Space) 2
  have hχ : tsupport seedBaseCutoff ⊆ K := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x h
    by_contra hx
    have hx' : 2 < ‖x‖ := lt_of_not_ge (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hx)
    have hSq : (2:ℝ)^2 ≤ ‖x‖^2 := pow_le_pow_left₀ zero_le_two hx'.le _
    exact h (seedBaseCutoff_zero (by linarith only [hSq]))
  exact VectorPotential.tsupport_curl_subset _ K Metric.isClosed_closedBall
    (fun i => (tsupport_mul_subset_left : tsupport (fun x => seedBaseCutoff x*
      VectorPotential.linearPotential (baseMatrix X) i x) ⊆ tsupport seedBaseCutoff).trans hχ)

theorem exists_seedBaseField_spatialDerivativeL2_uniform :
    ∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧ ∀ X : ℝ, 2 ≤ X → ∀ (i : Fin 3) (n : ℕ) (w : Fin n → Fin 3),
      let f (x : Space) := (iteratedFDeriv ℝ n (fun y => seedBaseField X y i) x) (fun j => axis (w j))
      MemLp f 2 (volume : Measure Space) ∧ lpNorm f 2 volume ≤ A*R^n*(n.factorial:ℝ)^2 := by
  obtain ⟨B,R,hB,hR,hJet⟩ := exists_seedBaseField_coordinateGevrey_uniform
  let K := Metric.closedBall (0:Space) 2
  let M := ((volume K)^(1/2:ℝ))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hM : M ≠ ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
    |>.ne
  refine ⟨B*M.toReal,R,by positivity,hR,?_⟩
  intro X hX i n w f
  let p (x : Space) := seedBaseField X x i
  let I (j : Fin n) := axis (w j)
  let D := B*R^n*(n.factorial:ℝ)^2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hp : ContDiff ℝ ∞ p :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (seedBaseField_contDiff X)
  have hf : Continuous f :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Space) ℝ I).continuous.comp
      (hp.continuous_iteratedFDeriv (mod_cast le_top))
  have hBound (x : Space) : ‖f x‖ ≤ D := by
    have h := (iteratedFDeriv ℝ n p x).le_opNorm I
    have hI : ∀ j : Fin n, ‖I j‖ = 1 := fun j => by simp [I,axis,PiLp.norm_single]
    change ‖f x‖ ≤ ‖iteratedFDeriv ℝ n p x‖*(∏ j, ‖I j‖) at h
    exact (by simpa only [hI,Finset.prod_const_one,mul_one] using h : ‖f x‖ ≤ ‖iteratedFDeriv ℝ n p x‖).trans
      (hJet X hX i n x)
  have hZero (x : Space) (hx : x ∉ K) : f x = 0 := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isClosed.isOpen_compl.mem_nhds hx
    have hP : p =ᶠ[𝓝 x] (0 : Space → ℝ) := by
      filter_upwards [hNear] with y hy
      have hy' : y ∉ tsupport (seedBaseField X) := fun h => hy (seedBaseField_commonSupport X h)
      change seedBaseField X y i = 0
      rw [image_eq_zero_of_notMem_tsupport hy']
      rfl
    have he := (hP.iteratedFDeriv ℝ n).eq_of_nhds
    change iteratedFDeriv ℝ n p x I = 0
    rw [he]
    cases n with
    | zero => simp
    | succ n => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
  have hEstimate : eLpNorm f 2 volume ≤ ENNReal.ofReal D*M := calc
    _ ≤ eLpNorm (K.indicator (fun _ => D)) 2 volume := by
      apply eLpNorm_mono_real
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hBound x
      · rw [indicator_of_notMem hx,hZero x hx,norm_zero]
    _ = _ := by
      rw [eLpNorm_indicator_const hK.isClosed.measurableSet (by norm_num) (by norm_num),
        Real.enorm_eq_ofReal hD]
      norm_num [M]
  have hTop : ENNReal.ofReal D*M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have hp2 : MemLp f 2 volume := ⟨hf.aestronglyMeasurable,hEstimate.trans_lt hTop.lt_top⟩
  refine ⟨hp2,?_⟩
  rw [← toReal_eLpNorm hp2.1]
  calc
    _ ≤ (ENNReal.ofReal D*M).toReal := ENNReal.toReal_mono hTop hEstimate
    _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD]; dsimp only [D]; ring

end ChaplyginBlowup.Seed
