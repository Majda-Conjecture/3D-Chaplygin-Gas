import ChaplyginBlowup.AcousticDriveSymmetricTrace

/-! The acoustic energy used in the differentiated estimate measures
the kinetic scalar. The paper's solution norm uses the physical scalar
after multiplication by the square of the sound speed. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem AcousticDriveSolution.symmetricTrace_eq_soundPowerMultiplier {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J) (W : Trace T EnergySpace)
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hW : ∀ t : Icc 0 T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd)) :
    let P : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      W t x = (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^(2:ℝ)-1) • P) (Y.energyTrace t x) := by
  intro P t
  filter_upwards [hW t] with x hx
  rw [hx,Real.rpow_two,add_apply,id_apply,smul_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · let r := c (t,x)^2
    have hr : r ≠ 0 := pow_ne_zero 2 (hC t x)
    change (W t x).fst = r⁻¹*(W t x).fst+(r-1)*(r⁻¹*(W t x).fst)
    calc
      _ = (r*r⁻¹)*(W t x).fst := by rw [mul_inv_cancel₀ hr,one_mul]
      _ = _ := by ring
  · change (W t x).snd = (W t x).snd+(c (t,x)^2-1) • (0:Space)
    rw [smul_zero,add_zero]

theorem AcousticDriveSolution.kineticTrace_eq_soundPowerMultiplier {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J) (W : Trace T EnergySpace)
    (hc : ∀ (t : Icc (0:ℝ) T) x, 0 ≤ c (t,x))
    (hW : ∀ t : Icc 0 T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd)) :
    let P : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      Y.energyTrace t x = (ContinuousLinearMap.id ℝ AcousticFibre+
        ((c (t,x))^(-2:ℝ)-1) • P) (W t x) := by
  intro P t
  filter_upwards [hW t] with x hx
  rw [hx,Real.rpow_neg (hc t x),Real.rpow_two,add_apply,id_apply,smul_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ((c (t,x))^2)⁻¹*(W t x).fst =
      (W t x).fst+(((c (t,x))^2)⁻¹-1)*(W t x).fst
    ring
  · change (W t x).snd = (W t x).snd+(((c (t,x))^2)⁻¹-1) • (0:Space)
    rw [smul_zero,add_zero]

theorem AcousticDriveSolution.norm_symmetricTrace_le_of_soundRange {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J) (W : Trace T EnergySpace)
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hW : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd))
    {C : ℝ} (hC₀ : 0 ≤ C) (hBound : ∀ (t : Icc (0:ℝ) T) x, |c (t,x)| ≤ C) :
    let P : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    ‖W‖ ≤ (1+(C^2+1)*‖P‖)*‖Y.energyTrace‖ := by
  intro P
  let K := 1+(C^2+1)*‖P‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  apply (ContinuousMap.norm_le _ (mul_nonneg hK (norm_nonneg _))).mpr
  intro t
  have hPoint : ‖W t‖ ≤ K*‖Y.energyTrace t‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Y.symmetricTrace_eq_soundPowerMultiplier W hC hW t] with x hx
    let w : AcousticFibre := Y.energyTrace t x
    have hc₂ : c (t,x)^2 ≤ C^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC₀).mpr (hBound t x)
    have hCoeff : |c (t,x)^2-1| ≤ C^2+1 := by
      calc
        _ ≤ |c (t,x)^2| + |(1 : ℝ)| := abs_sub _ _
        _ = c (t,x)^2+1 := by rw [abs_of_nonneg (sq_nonneg _),abs_one]
        _ ≤ _ := add_le_add hc₂ le_rfl
    change W t x = (ContinuousLinearMap.id ℝ AcousticFibre+
      ((c (t,x))^(2:ℝ)-1) • P) w at hx
    rw [hx,Real.rpow_two,add_apply,id_apply,smul_apply]
    calc
      _ ≤ ‖w‖+‖(c (t,x)^2-1) • P w‖ := norm_add_le _ _
      _ ≤ ‖w‖+(C^2+1)*(‖P‖*‖w‖) := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul hCoeff (P.le_opNorm _) (norm_nonneg _) (by positivity))
      _ = K*‖w‖ := by dsimp only [K]; ring
  exact hPoint.trans (mul_le_mul_of_nonneg_left (Y.energyTrace.norm_coe_le_norm t) hK)

end ChaplyginBlowup.Acoustic
