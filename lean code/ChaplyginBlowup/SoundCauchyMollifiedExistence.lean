import ChaplyginBlowup.SoundCauchyRegularisation
import Mathlib.Analysis.ODE.ExistUnique

/-! The spatially regularised nonlinear sound equation has a genuine
Cauchy solution in the physical Hilbert space for each fixed smoothing
scale. The time supplied here is allowed to depend on that scale. -/

noncomputable section

open Set Metric
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre

private theorem exists_cauchy_of_lipschitzOn_balls (F : H → H)
    (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall (0:H) R)) (y₀ : H) :
    ∃ T : ℝ, 0 < T ∧ ∃ Y : ℝ → H, Y 0 = y₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (F (Y t)) (Icc 0 T) t := by
  let R := ‖y₀‖+1
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨K,hFK⟩ := hF R hR
  have hSub : closedBall y₀ (1:ℝ) ⊆ closedBall (0:H) R := by
    intro u hu
    have hu' : ‖u-y₀‖ ≤ 1 := by simpa only [mem_closedBall,dist_eq_norm] using hu
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    calc
      ‖u‖ = ‖(u-y₀)+y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖u-y₀‖+‖y₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith only [hu']
  have hLip : LipschitzOnWith K F (closedBall y₀ (1:ℝ)) := hFK.mono hSub
  let L : ℝ≥0 := ⟨‖F y₀‖+K,add_nonneg (norm_nonneg _) K.coe_nonneg⟩
  have hB (u : H) (hu : u ∈ closedBall y₀ (1:ℝ)) : ‖F u‖ ≤ L := by
    have hu' : ‖u-y₀‖ ≤ 1 := by simpa only [mem_closedBall,dist_eq_norm] using hu
    have hD := hLip.dist_le_mul u hu y₀ (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))
    simp only [dist_eq_norm] at hD
    calc
      ‖F u‖ = ‖(F u-F y₀)+F y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖F u-F y₀‖+‖F y₀‖ := norm_add_le _ _
      _ ≤ (K:ℝ)+‖F y₀‖ := add_le_add
        (hD.trans ((mul_le_mul_of_nonneg_left hu' K.coe_nonneg).trans_eq (mul_one _))) le_rfl
      _ = L := add_comm ..
  let T := ((L:ℝ)+1)⁻¹
  have hT : 0 < T := by dsimp only [T]; positivity
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hPicard : IsPicardLindelof (fun (_ : ℝ) => F) t₀ y₀ 1 0 L K := by
    refine ⟨fun _ _ => hLip,fun _ _ => continuousOn_const,fun _ _ => hB,?_⟩
    change (L:ℝ)*max (T-0) (0-0) ≤ (1:ℝ)-0
    rw [sub_zero,sub_zero,max_eq_left hT.le,sub_zero]
    change (L:ℝ)*((L:ℝ)+1)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨Y,hY₀,hY⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨T,hT,Y,hY₀,hY⟩

set_option maxHeartbeats 4800000 in
theorem exists_soundMollifiedCauchy (n : ℕ) (y₀ : H) :
    ∃ T : ℝ, 0 < T ∧ ∃ Y : List Space → ℝ → H,
      (∀ l, Y l 0 = spatialMollifierJet n l y₀) ∧
      (∀ l e t, IsSpatialWeakDerivative e (Y l t) (Y (e::l) t)) ∧
      (∀ l t, t ∈ Icc 0 T → HasDerivWithinAt (Y l)
        (spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (Y []) (soundMollifiedRhs n (Y [] t)) (Icc 0 T) t) := by
  let J := spatialMollifier n (K := AcousticFibre)
  let F := soundMollifiedFlux n ∘ J
  have hF (R : ℝ) (hR : 0 ≤ R) :
      ∃ L : ℝ≥0, LipschitzOnWith L F (closedBall (0:H) R) := by
    obtain ⟨L,hL⟩ := exists_soundMollifiedFlux_lipschitzOn n hR
    refine ⟨L,LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
    have hJ : MapsTo J (closedBall (0:H) R) (closedBall (0:H) R) := by
      intro w hw
      simp only [mem_closedBall,dist_zero_right] at hw ⊢
      exact (spatialMollifier_norm_apply_le n _).trans hw
    refine (hL.dist_le_mul (J u) (hJ hu) (J v) (hJ hv)).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    simp only [dist_eq_norm,← map_sub]
    exact spatialMollifier_norm_apply_le n _
  obtain ⟨T,hT,V,hV₀,hV⟩ := exists_cauchy_of_lipschitzOn_balls F hF y₀
  let Y (l : List Space) (t : ℝ) := spatialMollifierJet n l (V t)
  have hY (l : List Space) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (Y l) (spatialMollifierJet n l (soundMollifiedFlux n (Y [] t))) (Icc 0 T) t := by
    simpa only [Y,spatialMollifierJet_nil,F,J,Function.comp_def] using
      ((spatialMollifierJet n l).hasFDerivAt.comp_hasDerivWithinAt t (hV t ht))
  refine ⟨T,hT,Y,fun l => congrArg (spatialMollifierJet n l) hV₀,?_,hY,?_⟩
  · exact fun l e t => spatialMollifierJet_weakDerivative n l e (V t)
  · intro t ht
    simpa only [spatialMollifierJet_nil,soundMollifiedRhs] using hY [] t ht

end ChaplyginBlowup.Acoustic
