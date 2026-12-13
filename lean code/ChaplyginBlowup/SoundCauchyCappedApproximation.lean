import ChaplyginBlowup.SoundCauchyMollifiedExistence

/-! A norm cutoff gives regularised solutions on an arbitrary closed
time interval. On the ball where the cutoff is one, their equations
are the original spatially mollified Cauchy equations. -/

noncomputable section

open Set Metric
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

private theorem exists_bounded_cauchy_on_Icc {T : ℝ} (hT : 0 ≤ T) (y₀ : H)
    (F : H → H) (L : ℝ≥0) (hBound : ∀ u, ‖F u‖ ≤ L)
    (hF : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall (0:H) R)) :
    ∃ Y : ℝ → H, Y 0 = y₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (F (Y t)) (Icc 0 T) t := by
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  let a : ℝ≥0 := ⟨1+(L:ℝ)*T,by positivity⟩
  let R := (a:ℝ)+‖y₀‖
  have hR : 0 ≤ R := add_nonneg a.coe_nonneg (norm_nonneg _)
  obtain ⟨K,hK⟩ := hF R hR
  have hBall : closedBall y₀ (a:ℝ) ⊆ closedBall (0:H) R :=
    closedBall_subset_closedBall' (by rw [dist_zero_right])
  have hPL : IsPicardLindelof (fun (_ : ℝ) => F) t₀ y₀ a 0 L K := by
    refine ⟨fun _ _ => hK.mono hBall,fun _ _ => continuousOn_const,fun _ _ u _ => hBound u,?_⟩
    change (L:ℝ)*max (T-0) (0-0) ≤ (1+L*T)-0
    rw [sub_zero,sub_zero,max_eq_left hT,sub_zero]
    linarith
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

def soundMollifiedCap (R : ℝ) (u : H) : ℝ := max 0 (min 1 (R+1-‖u‖))

theorem soundMollifiedCap_range (R : ℝ) (u : H) : soundMollifiedCap R u ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem soundMollifiedCap_eq_one {R : ℝ} {u : H} (h : ‖u‖ ≤ R) : soundMollifiedCap R u = 1 := by
  unfold soundMollifiedCap
  rw [min_eq_left (by linarith only [h]),max_eq_right zero_le_one]

private theorem soundMollifiedCap_eq_zero {R : ℝ} {u : H} (h : R+1 ≤ ‖u‖) :
    soundMollifiedCap R u = 0 := by
  unfold soundMollifiedCap
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

private theorem soundMollifiedCap_lipschitz (R : ℝ) : LipschitzWith 1 (soundMollifiedCap R) := by
  have h : LipschitzWith 1 (fun u : H => R+1-‖u‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
    rw [show (R+1-‖u‖)-(R+1-‖v‖) = ‖v‖-‖u‖ by ring,abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  exact (h.const_min 1).const_max 0

private theorem soundMollifiedFlux_zero (n : ℕ) : soundMollifiedFlux n (0:H) = 0 := by
  simp only [soundMollifiedFlux,map_zero,Finset.sum_const_zero]

private theorem soundMollifiedFlux_norm_le_of_lipschitz {n : ℕ} {R : ℝ} {L : ℝ≥0}
    (hR : 0 ≤ R) (h : LipschitzOnWith L (soundMollifiedFlux n) (closedBall (0:H) R))
    {u : H} (hu : u ∈ closedBall (0:H) R) :
    ‖soundMollifiedFlux n u‖ ≤ (L:ℝ)*R := by
  have hD := h.dist_le_mul u hu 0 (mem_closedBall_self hR)
  simp only [soundMollifiedFlux_zero,dist_zero_right] at hD
  exact hD.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mem_closedBall,dist_zero_right] using hu) L.coe_nonneg)

private def soundMollifiedCappedFlux (n : ℕ) (R : ℝ) (u : H) : H :=
  soundMollifiedCap R u • soundMollifiedFlux n u

private theorem soundMollifiedCappedFlux_lipschitzOn (n : ℕ) (R : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ≥0, LipschitzOnWith C (soundMollifiedCappedFlux n R) (closedBall (0:H) B) := by
  obtain ⟨K,hK⟩ := exists_soundMollifiedFlux_lipschitzOn n hB
  let L : ℝ≥0 := ⟨(K:ℝ)+(K:ℝ)*B,by positivity⟩
  refine ⟨L,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  let α := soundMollifiedCap R u
  let β := soundMollifiedCap R v
  let U := soundMollifiedFlux n u
  let V := soundMollifiedFlux n v
  have hα := soundMollifiedCap_range R u
  have hδ := (soundMollifiedCap_lipschitz R).dist_le_mul u v
  have hΔ := hK.dist_le_mul u hu v hv
  have hV := soundMollifiedFlux_norm_le_of_lipschitz hB hK hv
  rw [dist_eq_norm,dist_eq_norm] at hΔ
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul] at hδ
  rw [dist_eq_norm,dist_eq_norm]
  change ‖α • U-β • V‖ ≤ ((K:ℝ)+(K:ℝ)*B)*‖u-v‖
  rw [show α • U-β • V = α • (U-V)+(α-β) • V by rw [smul_sub,sub_smul]; abel]
  calc
    _ ≤ ‖α • (U-V)‖+‖(α-β) • V‖ := norm_add_le ..
    _ = |α| * ‖U-V‖ + |α-β| * ‖V‖ := by simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ (K:ℝ)*‖u-v‖+‖u-v‖*((K:ℝ)*B) := by
      apply add_le_add
      · exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa only [α,abs_of_nonneg hα.1] using hα.2)).trans hΔ
      · exact mul_le_mul hδ hV (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 5000000 in
theorem exists_soundMollifiedCauchy_capped (n : ℕ) (y₀ : H) {R T : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∃ Y : List Space → ℝ → H,
      (∀ l, Y l 0 = spatialMollifierJet n l y₀) ∧
      (∀ l e t, IsSpatialWeakDerivative e (Y l t) (Y (e::l) t)) ∧
      (∀ l t, t ∈ Icc 0 T → HasDerivWithinAt (Y l)
        (soundMollifiedCap R (Y [] t) • spatialMollifierJet n l (soundMollifiedFlux n (Y [] t)))
        (Icc 0 T) t) := by
  let J := spatialMollifier n (K := AcousticFibre)
  let F := soundMollifiedCappedFlux n R ∘ J
  have hR' : 0 ≤ R+1 := by positivity
  obtain ⟨K,hK⟩ := exists_soundMollifiedFlux_lipschitzOn n hR'
  let L : ℝ≥0 := ⟨(K:ℝ)*(R+1),by positivity⟩
  have hBound (u : H) : ‖F u‖ ≤ L := by
    let z := J u
    change ‖soundMollifiedCap R z • soundMollifiedFlux n z‖ ≤ L
    by_cases hz : ‖z‖ ≤ R+1
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (soundMollifiedCap_range R z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (soundMollifiedCap_range R z).2).trans
        (soundMollifiedFlux_norm_le_of_lipschitz hR' hK
          (mem_closedBall.mpr (by simpa only [dist_zero_right] using hz)))
    · rw [soundMollifiedCap_eq_zero (le_of_not_ge hz),zero_smul,norm_zero]
      exact L.coe_nonneg
  have hF (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ≥0, LipschitzOnWith C F (closedBall (0:H) B) := by
    obtain ⟨C,hC⟩ := soundMollifiedCappedFlux_lipschitzOn n R hB
    refine ⟨C,LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
    have hJ : MapsTo J (closedBall (0:H) B) (closedBall (0:H) B) := by
      intro w hw
      simp only [mem_closedBall,dist_zero_right] at hw ⊢
      exact (spatialMollifier_norm_apply_le n _).trans hw
    refine (hC.dist_le_mul (J u) (hJ hu) (J v) (hJ hv)).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    simpa only [dist_eq_norm,← map_sub] using spatialMollifier_norm_apply_le n (u-v)
  obtain ⟨V,hV₀,hV⟩ := exists_bounded_cauchy_on_Icc hT y₀ F L hBound hF
  let Y (l : List Space) (t : ℝ) := spatialMollifierJet n l (V t)
  refine ⟨Y,fun l => congrArg (spatialMollifierJet n l) hV₀,
    fun l e t => spatialMollifierJet_weakDerivative n l e (V t),?_⟩
  intro l t ht
  simpa only [Y,spatialMollifierJet_nil,F,J,soundMollifiedCappedFlux,Function.comp_def,map_smul] using
    ((spatialMollifierJet n l).hasFDerivAt.comp_hasDerivWithinAt t (hV t ht))

end ChaplyginBlowup.Acoustic
