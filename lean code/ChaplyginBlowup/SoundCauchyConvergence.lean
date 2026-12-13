import ChaplyginBlowup.SoundCauchyUniformSlab
import ChaplyginBlowup.SoundCauchyL2Stability
import ChaplyginBlowup.SoundCauchyMollifierConsistency
import ChaplyginBlowup.SpatialWeakDerivativeLimit

/-! Compare the nonlinear regularisations on the common closed interval.
Spatial weak derivatives of the limiting trajectory are obtained from the
same solutions by the existing strong spatial jet limit. -/

noncomputable section

open Set Filter Finset
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

set_option maxHeartbeats 10000000 in
theorem soundMollifiedCauchy_cauchySeq {T : ℝ} {L : ℝ} (hL : 0 < L)
    (u₀ : List Space → H)
    (hU₀ : ∀ i : Fin 3, IsSpatialWeakDerivative (axis i) (u₀ []) (u₀ [axis i]))
    (Y : ℕ → List Space → ℝ → H) (hY₀ : ∀ n, Y n [] 0 = spatialMollifier n (u₀ []))
    (hWeak : ∀ n t l e, IsSpatialWeakDerivative e (Y n l t) (Y n (e::l) t))
    (hLow : ∀ n t, t ∈ Icc 0 T → ∀ k ≤ 5, spatialWordMaximum (fun l => Y n l t) k ≤ L)
    (hY : ∀ n l t, t ∈ Icc 0 T → HasDerivWithinAt (Y n l)
      (spatialMollifierJet n l (soundMollifiedFlux n (Y n [] t))) (Icc 0 T) t) :
    let U (n : ℕ) : C(Icc (0:ℝ) T,H) := ⟨fun t => Y n [] t,
      continuousOn_iff_continuous_restrict.mp (fun t ht => (hY n [] t ht).continuousWithinAt)⟩
    CauchySeq U := by
  intro U
  letI : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨D,hD,hGradient⟩ := exists_uniform_mollifiedGradient_bound (K := AcousticFibre)
  obtain ⟨C,hC,hConsistent⟩ := exists_soundMollifiedRhs_consistency L hL
  obtain ⟨S,hS,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := AcousticFibre)
  let R (n : ℕ) := soundMollifiedRhs n
  let A := ∑ i : Fin 3, ‖u₀ [axis i]‖
  let B := (∑ i : Fin 3, ‖soundPrincipal (axis i)‖)*(D*L+2*(D*L))
  let K := B+1
  let Q := Real.sqrt ((A^2+C^2)*Real.exp (K*T))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hK : 0 ≤ K := add_nonneg hB zero_le_one
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hGrad (n m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      ‖fderiv ℝ (spatialMollifierJetField n [] (Y m [] t)) x‖ ≤ D*L :=
    hGradient n (fun l => Y m l t) 3 le_rfl (fun l e _ => hWeak m t l e) hL.le
      (fun k hk => hLow m t ht k (hk.trans (by decide))) x
  have hScale (n m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖R n (Y m [] t)-R m (Y m [] t)‖ ≤ C*(smoothingRadius n+smoothingRadius m) := by
    let u (l : List Space) := Y m l t
    have hu := (hSup u 2 (fun l _ e => hWeak m t l e) [] (by decide)).2
    let F := soundPhysicalFlux u hu
    calc
      _ ≤ ‖R n (Y m [] t)-F‖+‖R m (Y m [] t)-F‖ := by
        rw [norm_sub_rev (R m (Y m [] t)) F]
        exact norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ C*smoothingRadius n+C*smoothingRadius m := add_le_add
        (hConsistent n u (hWeak m t) (hLow m t ht) hu)
        (hConsistent m u (hWeak m t) (hLow m t ht) hu)
      _ = _ := (mul_add ..).symm
  have hDist (n m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖Y n [] t-Y m [] t‖ ≤ Q*(smoothingRadius n+smoothingRadius m) := by
    let δ := smoothingRadius n+smoothingRadius m
    have hδ : 0 ≤ δ := add_nonneg (smoothingRadius_pos n).le (smoothingRadius_pos m).le
    let w (s : ℝ) := Y n [] s-Y m [] s
    let P (s : ℝ) := R n (Y n [] s)-R n (Y m [] s)
    let F (s : ℝ) := R n (Y m [] s)-R m (Y m [] s)
    let E (s : ℝ) := ‖w s‖^2+(C*δ)^2
    let dE (s : ℝ) := 2*⟪w s,P s+F s⟫
    have hDE (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt E (dE s) (Icc 0 T) s := by
      have hD' := (hY n [] s hs).sub (hY m [] s hs)
      rw [spatialMollifierJet_nil,spatialMollifierJet_nil] at hD'
      have hEq : spatialMollifier n (soundMollifiedFlux n (Y n [] s))-
          spatialMollifier m (soundMollifiedFlux m (Y m [] s)) = P s+F s := by
        change R n (Y n [] s)-R m (Y m [] s) = P s+F s
        exact (sub_add_sub_cancel ..).symm
      rw [hEq] at hD'
      exact hD'.norm_sq.add_const _
    have hRate (s : ℝ) (hs : s ∈ Icc 0 T) : dE s ≤ K*E s := by
      have hPrincipal : 2*⟪w s,P s⟫ ≤ B*‖w s‖^2 :=
        soundMollifiedRhs_difference_l2_energy_le n (Y n [] s) (Y m [] s)
          (show 0 ≤ D*L by positivity) (show 0 ≤ D*L by positivity)
          (hGrad n n s hs) (hGrad n m s hs)
      have hForcing : ⟪w s,F s⟫ ≤ ‖w s‖*(C*δ) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hScale n m s hs) (norm_nonneg _))
      rw [show dE s = 2*⟪w s,P s⟫+2*⟪w s,F s⟫ by
        simp only [dE,inner_add_right,mul_add]]
      dsimp only [K,E]
      nlinarith only [hPrincipal,hForcing,sq_nonneg (‖w s‖-C*δ),
        mul_nonneg hB (sq_nonneg (C*δ))]
    have hInit : ‖w 0‖ ≤ δ*A := by
      dsimp only [w,δ]
      rw [hY₀ n,hY₀ m,add_mul]
      rw [show spatialMollifier n (u₀ [])-spatialMollifier m (u₀ []) =
        (spatialMollifier n (u₀ [])-u₀ [])-(spatialMollifier m (u₀ [])-u₀ []) by abel]
      exact (norm_sub_le _ _).trans (add_le_add
        (spatialMollifier_error_le n (u₀ []) (fun i => u₀ [axis i]) hU₀)
        (spatialMollifier_error_le m (u₀ []) (fun i => u₀ [axis i]) hU₀))
    have hInitE : E 0 ≤ δ^2*(A^2+C^2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hInit 2
      dsimp only [E]
      rw [mul_pow] at h
      nlinarith only [h,show (C*δ)^2 = δ^2*C^2 by ring]
    have hFinal : ‖w t‖^2 ≤ (Q*δ)^2 := calc
      _ ≤ E t := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ E 0*Real.exp (K*t) := soundCauchy_energy_le_exp_of_closed_growth hDE hRate t ht
      _ ≤ (δ^2*(A^2+C^2))*Real.exp (K*T) := mul_le_mul hInitE
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) (Real.exp_pos _).le (by positivity)
      _ = _ := by
        rw [mul_pow,show Q^2 = (A^2+C^2)*Real.exp (K*T) from Real.sq_sqrt (by positivity)]
        ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hQ hδ)).mp hFinal
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let r := ε/(4*(Q+1))
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smoothingRadius_zero.eventually (Iio_mem_nhds hr))
  refine ⟨N,fun n hn m hm => ?_⟩
  have hBound : ‖U n-U m‖ ≤ Q*(smoothingRadius n+smoothingRadius m) :=
    (ContinuousMap.norm_le _ (mul_nonneg hQ
      (add_nonneg (smoothingRadius_pos n).le (smoothingRadius_pos m).le))).mpr
      fun t => hDist n m t t.property
  rw [dist_eq_norm]
  apply hBound.trans_lt
  calc
    _ ≤ Q*(r+r) := mul_le_mul_of_nonneg_left (add_le_add (hN n hn).le (hN m hm).le) hQ
    _ ≤ (Q+1)*(r+r) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = ε/2 := by dsimp only [r]; field_simp [show Q+1 ≠ 0 by positivity] <;> norm_num
    _ < ε := half_lt_self hε

end ChaplyginBlowup.Acoustic
