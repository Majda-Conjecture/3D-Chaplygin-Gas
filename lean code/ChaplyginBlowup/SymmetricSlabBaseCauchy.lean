import ChaplyginBlowup.SymmetricSlabJetEnergy
import ChaplyginBlowup.SpatialMollifierError
import ChaplyginBlowup.SeedGevreySqrtEnergy
import Mathlib.Topology.ContinuousMap.Compact

/-! Comparing regularizations in the same physical energy norm
gives strong uniform convergence of the base trajectories. -/

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 6500000 in
theorem regularised_cauchy_in_time {T C : ℝ} (S : SymmetricSlabCoefficients T K)
    (x : L²) (dx : Fin 3 → L²)
    (hx : ∀ i, IsSpatialWeakDerivative (axis i) x (dx i))
    (F : ℝ → L²) (U : ℕ → ℝ → L²)
    (h₀ : ∀ n, U n 0 = spatialMollifier n x) :
    let R (n : ℕ) (t : ℝ) (u : L²) := S.regularised ⊤ n t u + spatialMollifier n (F t)
    ∀ (hD : ∀ n t, t ∈ Icc 0 T → HasDerivAt (U n) (R n t (U n t)) t),
      (∀ n m t, t ∈ Icc 0 T →
        ‖R n t (U m t)-R m t (U m t)‖ ≤ C*(smoothingRadius n+smoothingRadius m)) →
      let X (n : ℕ) : C(Icc (0:ℝ) T,L²) :=
        ⟨fun t => U n t, continuousOn_iff_continuous_restrict.mp
          (fun t ht => (hD n t ht).continuousAt.continuousWithinAt)⟩
      CauchySeq X := by
  intro R hD hScale X
  letI : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let L := 2*S.energyGrowth+1
  let A := ∑ i, ‖dx i‖
  let P := Real.sqrt ((A^2+C^2)*Real.exp (L*T))
  have hL : 0 ≤ L := by dsimp only [L]; linarith only [S.energyGrowth_nonneg]
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hDist (n m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖U n t-U m t‖ ≤ P*(smoothingRadius n+smoothingRadius m) := by
    let δ := smoothingRadius n+smoothingRadius m
    have hδ : 0 ≤ δ := add_nonneg (smoothingRadius_pos n).le (smoothingRadius_pos m).le
    let w (s : ℝ) := U n s-U m s
    let E (s : ℝ) := ‖w s‖^2+(C*δ)^2
    let J (s : ℝ) := R n s (U m s)-R m s (U m s)
    let d (s : ℝ) := 2*⟪w s,S.regularised ⊤ n s (w s)+J s⟫
    have hEq (s : ℝ) : R n s (U n s)-R m s (U m s) =
        S.regularised ⊤ n s (w s)+J s := by
      simp only [R,w,J,map_sub]
      abel
    have hDE (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt E (d s) s := by
      have hDiff := (hD n s hs).sub (hD m s hs)
      rw [hEq] at hDiff
      exact hDiff.norm_sq.add_const _
    have hRate (s : ℝ) (hs : s ∈ Icc 0 T) : d s ≤ L*E s := by
      have hS := S.regularised_top_quadratic_le n hs (w s)
      have hF : ⟪w s,J s⟫ ≤ ‖w s‖*(C*δ) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hScale n m s hs) (norm_nonneg _))
      unfold d
      rw [inner_add_right]
      dsimp only [L,E]
      nlinarith only [hS,hF,sq_nonneg (‖w s‖-C*δ),mul_nonneg S.energyGrowth_nonneg (sq_nonneg (C*δ))]
    have hInit : ‖w 0‖ ≤ δ*A := by
      unfold w
      rw [h₀ n,h₀ m]
      change ‖spatialMollifier n x-spatialMollifier m x‖ ≤
        (smoothingRadius n+smoothingRadius m)*A
      rw [show spatialMollifier n x-spatialMollifier m x =
          (spatialMollifier n x-x)-(spatialMollifier m x-x) by abel,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (spatialMollifier_error_le n x dx hx) (spatialMollifier_error_le m x dx hx))
    have hInitE : E 0 ≤ δ^2*(A^2+C^2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hInit 2
      dsimp only [E]
      rw [mul_pow] at h
      nlinarith only [h,show (C*δ)^2 = δ^2*C^2 by ring]
    have hGrow := sound_energy_le_exp_of_growth hDE hRate t ht
    have hFinal : ‖w t‖^2 ≤ (P*δ)^2 := calc
      _ ≤ E t := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ E 0*Real.exp (L*t) := hGrow
      _ ≤ (δ^2*(A^2+C^2))*Real.exp (L*T) :=
        mul_le_mul hInitE (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL))
          (Real.exp_pos _).le (by positivity)
      _ = _ := by
        rw [mul_pow,show P^2 = (A^2+C^2)*Real.exp (L*T) from Real.sq_sqrt (by positivity)]
        ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP hδ)).mp hFinal
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let r := ε/(4*(P+1))
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smoothingRadius_zero.eventually (Iio_mem_nhds hr))
  refine ⟨N,fun n hn m hm => ?_⟩
  have hBound : ‖X n-X m‖ ≤ P*(smoothingRadius n+smoothingRadius m) :=
    (ContinuousMap.norm_le _ (mul_nonneg hP
      (add_nonneg (smoothingRadius_pos n).le (smoothingRadius_pos m).le))).mpr
      fun t => hDist n m t t.property
  rw [dist_eq_norm]
  apply hBound.trans_lt
  calc
    _ ≤ P*(r+r) := mul_le_mul_of_nonneg_left (add_le_add (hN n hn).le (hN m hm).le) hP
    _ ≤ (P+1)*(r+r) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = ε/2 := by dsimp only [r]; field_simp [show P+1 ≠ 0 by positivity] <;> norm_num
    _ < ε := half_lt_self hε

end ChaplyginBlowup.SymmetricSlabCoefficients
