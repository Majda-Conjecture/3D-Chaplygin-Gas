import ChaplyginBlowup.ProfileTotalJetProduct

/-! Rate equations transfer bounds on the actual closed-slab derivatives.
The space derivative consumes the one order gained on passing to a rate. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ProfileTotalJetBound.mono_budget {T a r : ℝ} {N p : ℕ} {u : ℝ × D → E} {H K : ℕ → ℝ}
    (h : ProfileTotalJetBound T u N p a r H) (hr : 0 ≤ r) (hHK : ∀ k ≤ N, H k ≤ K k) :
    ProfileTotalJetBound T u N p a r K := by
  intro t k hk x m
  exact (h t k hk x m).trans (mul_le_mul_of_nonneg_right (hHK k hk) (by unfold weight; positivity))

theorem ProfileMixedJetBound.total_zero {T a r H : ℝ} {u : ℝ × D → E} (h : ProfileMixedJetBound T u 0 a r H)
    {K : ℕ → ℝ} (hK : K 0 = H) : ProfileTotalJetBound T u 0 0 a r K := by
  intro t k hk x m
  obtain rfl := Nat.eq_zero_of_le_zero hk
  simpa only [Nat.add_zero,hK] using h t 0 le_rfl x m

theorem ProfileTotalJetBound.map {T a r : ℝ} (hT : 0 < T) (L : E →L[ℝ] F)
    {N p : ℕ} {H : ℕ → ℝ} {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D))) (h : ProfileTotalJetBound T u N p a r H) :
    ProfileTotalJetBound T (L ∘ u) N p a r (fun k => ‖L‖ * H k) := by
  intro t k hk x m
  rw [profileSlabTimeSlice_map hT L hu]
  have hSm := profileSlabTimeSlice_contDiff hT hu k t
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [L.iteratedFDeriv_comp_left hSm.contDiffAt hm]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (h t k hk x m) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

theorem ProfileTotalJetBound.spatialDifferential {T a r : ℝ} (hT : 0 < T) {N p : ℕ} {H : ℕ → ℝ}
    {u : ℝ × D → E} (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (h : ProfileTotalJetBound T u N p a r H) :
    ProfileTotalJetBound T (fun z => fderiv ℝ (fun y => u (z.1,y)) z.2) N (p+1) a r H := by
  intro t k hk x m
  have he : profileSlabTimeSlice T (fun z : ℝ × D => fderiv ℝ (fun y => u (z.1,y)) z.2) k t =
      fderiv ℝ (profileSlabTimeSlice T u k t) := funext fun y =>
    (profile_timeJet_spatialSliceDerivative hT isOpen_univ hu k).2 (x := (t,y)) ⟨t.property,mem_univ _⟩
  rw [he]
  have hSm := profileSlabTimeSlice_contDiff hT hu k t
  have hGrad := (norm_iteratedFDerivWithin_precomp_fderiv_le isOpen_univ (mem_univ x) _ hSm.contDiffOn
     (ContinuousLinearMap.id ℝ D)).2 m
  have hb : ‖iteratedFDeriv ℝ m (fderiv ℝ (profileSlabTimeSlice T u k t)) x‖ ≤
      ‖iteratedFDeriv ℝ (m+1) (profileSlabTimeSlice T u k t) x‖ := by
    simpa only [comp_id,norm_id_le,iteratedFDerivWithin_univ] using
      hGrad.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_id_le (𝕜 := ℝ) (E := D)))
  have hOrder : m+1+k+p = m+k+(p+1) := by omega
  refine hb.trans ?_
  simpa only [hOrder] using h t k hk x (m+1)

theorem profileTotalJetBound_succ_of_rate {T a r : ℝ} (hT : 0 < T) {N p : ℕ} {H : ℕ → ℝ} {u v : ℝ × D → E}
    (hRate : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => u (s,x)) (v (t,x)) (Icc 0 T) (t:ℝ))
    (hu : ProfileTotalJetBound T u 0 p a r H) (hv : ProfileTotalJetBound T v N (p+1) a r (fun k => H (k+1))) :
    ProfileTotalJetBound T u (N+1) p a r H := by
  intro t k hk x m
  cases k with
  | zero => exact hu t 0 le_rfl x m
  | succ k =>
    have hEq : profileSlabTimeSlice T u (k+1) t = profileSlabTimeSlice T v k t := by
      funext y
      unfold profileSlabTimeSlice
      rw [iteratedDerivWithin_succ']
      apply iteratedDerivWithin_congr _ t.property
      intro s hs
      exact (hRate ⟨s,hs⟩ y).derivWithin (uniqueDiffOn_Icc hT s hs)
    rw [hEq]
    have hOrder : m+k+(p+1) = m+(k+1)+p := by omega
    simpa only [hOrder] using hv t k (Nat.le_of_succ_le_succ hk) x m

end ChaplyginBlowup.Ray
