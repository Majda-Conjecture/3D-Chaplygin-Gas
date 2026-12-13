import ChaplyginBlowup.RadialEnvelope

/-! Three spacetime estimates for radial multipliers, with constants 2 and √2. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace ChaplyginBlowup.Dyadic

variable {ι E F : Type*} [MeasurableSpace ι] [NormedAddCommGroup E] [NormedAddCommGroup F]
variable (τ : Measure ι) {B : ℝ → ℝ} {U : ι × Space → E} {V : ι × Space → F}

private theorem shell_envelope_bound (hm : AntitoneOn B (Ioi 0)) (hp : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hVU : ∀ᵐ p ∂τ.prod volume, 0 < ‖p.2‖ → ‖V p‖ ≤ B ‖p.2‖ * ‖U p‖) (j : ℤ) :
    shellL2 τ V j ≤ ‖B (radius j)‖ₑ * shellL2 τ U j := by
  rw [Real.enorm_of_nonneg (hp _ (radius_pos j))]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  have hs : MeasurableSet (cylinder (ι := ι) j) := measurable_snd (shell_measurable j)
  filter_upwards [ae_restrict_of_ae (s := cylinder j) hVU, ae_restrict_mem (μ := τ.prod volume) hs] with p hv hx
  have hx₁ : radius j ≤ ‖p.2‖ := hx.1
  have hpos := (radius_pos j).trans_le hx₁
  exact (hv hpos).trans (mul_le_mul_of_nonneg_right (hm (radius_pos j) hpos hx₁) (norm_nonneg _))

theorem envelope_multipliers (hm : AntitoneOn B (Ioi 0)) (hp : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hVU : ∀ᵐ p ∂τ.prod volume, 0 < ‖p.2‖ → ‖V p‖ ≤ B ‖p.2‖ * ‖U p‖) :
    sourceNorm τ V ≤ 2 * eLpNorm B 1 (volume.restrict (Ioi 0)) * localEnergy τ U ∧
    sourceNorm τ V ≤ (2:ℝ≥0∞)^((2:ℝ)⁻¹) * eLpNorm B 2 (volume.restrict (Ioi 0)) *
      eLpNorm U 2 (τ.prod volume) ∧
    eLpNorm V 2 (τ.prod volume) ≤ (2:ℝ≥0∞)^((2:ℝ)⁻¹) * eLpNorm B 2 (volume.restrict (Ioi 0)) *
      localEnergy τ U := by
  let A (j : ℤ) := ‖B (radius j)‖ₑ
  let W (j : ℤ) := weight j * A j
  let L := localEnergy τ U
  let B₂ := eLpNorm B 2 (volume.restrict (Ioi 0))
  have hb (j : ℤ) : shellL2 τ V j ≤ A j * shellL2 τ U j := shell_envelope_bound τ hm hp hVU j
  have hL (j : ℤ) : shellL2 τ V j ≤ W j * L := (hb j).trans
    ((mul_le_mul_right (shell_le_localEnergy τ U j) (A j)).trans_eq (by dsimp [W,L]; ac_rfl))
  have hs : (∑' j : ℤ, W j^2) ≤ 2 * B₂^2 := radial_envelope_L2 hm hp
  have hroot : ∀ x : ℝ≥0∞, (x^2)^((2:ℝ)⁻¹) = x :=
    ENNReal.pow_rpow_inv_natCast (n := 2) (by decide)
  have hw : (∑' j : ℤ, W j^2)^((2:ℝ)⁻¹) ≤ (2:ℝ≥0∞)^((2:ℝ)⁻¹) * B₂ := by
    calc
      _ ≤ (2*B₂^2)^((2:ℝ)⁻¹) := ENNReal.rpow_le_rpow hs (by norm_num)
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2:ℝ)⁻¹),hroot]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ ∑' j : ℤ, (weight j^2 * A j) * L := by
        apply ENNReal.tsum_le_tsum
        intro j
        exact (mul_le_mul_right (hL j) (weight j)).trans_eq (by simp only [W,pow_two]; ac_rfl)
      _ = _ := ENNReal.tsum_mul_right
      _ ≤ _ := mul_le_mul_left (radial_envelope_L1 hm hp) L
  · calc
      _ ≤ ∑' j : ℤ, W j * shellL2 τ U j := ENNReal.tsum_le_tsum fun j =>
        (mul_le_mul_right (hb j) (weight j)).trans_eq (mul_assoc _ _ _).symm
      _ ≤ _ := countable_cauchy W (shellL2 τ U)
      _ ≤ _ := by rw [shell_square_sum τ U,hroot]; exact mul_le_mul_left hw _
  · have hh : (eLpNorm V 2 (τ.prod volume))^2 ≤ (2 * B₂^2) * L^2 := by
      calc
        _ = _ := (shell_square_sum τ V).symm
        _ ≤ ∑' j : ℤ, W j^2 * L^2 := ENNReal.tsum_le_tsum fun j =>
          (pow_le_pow_left' (hL j) 2).trans_eq (mul_pow _ _ _)
        _ = _ := ENNReal.tsum_mul_right
        _ ≤ _ := mul_le_mul_left hs _
    calc
      _ = ((eLpNorm V 2 (τ.prod volume))^2)^((2:ℝ)⁻¹) := (hroot _).symm
      _ ≤ ((2 * B₂^2) * L^2)^((2:ℝ)⁻¹) := ENNReal.rpow_le_rpow hh (by norm_num)
      _ = _ := by simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2:ℝ)⁻¹),hroot,B₂,L]

/-- The three paper inequalities for the actual scalar radial multiplier. -/
theorem radial_multipliers [NormedSpace ℝ E] (U : ι × Space → E)
    (hm : AntitoneOn B (Ioi 0)) (hp : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    let V := fun p : ι × Space => B ‖p.2‖ • U p
    sourceNorm τ V ≤ 2 * eLpNorm B 1 (volume.restrict (Ioi 0)) * localEnergy τ U ∧
    sourceNorm τ V ≤ (2:ℝ≥0∞)^((2:ℝ)⁻¹) * eLpNorm B 2 (volume.restrict (Ioi 0)) * eLpNorm U 2 (τ.prod volume) ∧
    eLpNorm V 2 (τ.prod volume) ≤ (2:ℝ≥0∞)^((2:ℝ)⁻¹) * eLpNorm B 2 (volume.restrict (Ioi 0)) * localEnergy τ U := by
  apply envelope_multipliers τ hm hp
  exact Eventually.of_forall fun p hx => by rw [norm_smul,Real.norm_of_nonneg (hp _ hx)]


/-- The quadratic envelope term in both energy identities. The shell proof works
without assuming finite local energy in advance. -/
theorem quadratic_envelope (U : ι × Space → E) (hm : AntitoneOn B (Ioi 0))
    (hp : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    (∫⁻ p, ENNReal.ofReal (B ‖p.2‖) * ‖U p‖ₑ^2 ∂(τ.prod volume)) ≤
      2*eLpNorm B 1 (volume.restrict (Ioi 0))*(localEnergy τ U)^2 := by
  let f (p : ι × Space) := ENNReal.ofReal (B ‖p.2‖) * ‖U p‖ₑ^2
  let L := localEnergy τ U
  have full : (⋃ j : ℤ, cylinder (ι := ι) j) =ᵐ[τ.prod volume] univ := by
    apply eventuallyEq_univ.mpr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with p h
    exact mem_iUnion.mpr (exists_shell h)
  have hj (j : ℤ) : (∫⁻ p in cylinder j, f p ∂(τ.prod volume)) ≤
      (weight j^2*‖B (radius j)‖ₑ)*L^2 := by
    have hs : MeasurableSet (cylinder (ι := ι) j) := measurable_snd (shell_measurable j)
    calc
      _ ≤ ∫⁻ p in cylinder j, ‖B (radius j)‖ₑ * ‖U p‖ₑ^2 ∂(τ.prod volume) := by
        apply setLIntegral_mono' hs
        intro p hx
        have hy : radius j ≤ ‖p.2‖ := hx.1
        apply mul_le_mul_left _ _
        rw [Real.enorm_of_nonneg (hp _ (radius_pos j))]
        exact ENNReal.ofReal_le_ofReal (hm (radius_pos j) ((radius_pos j).trans_le hy) hy)
      _ = ‖B (radius j)‖ₑ * (shellL2 τ U j)^2 := by
        rw [lintegral_const_mul' _ _ (by finiteness),shellL2,l2_square_integral]
      _ ≤ ‖B (radius j)‖ₑ * (weight j*L)^2 :=
        mul_le_mul_right (pow_le_pow_left' (shell_le_localEnergy τ U j) _) _
      _ = _ := by rw [mul_pow]; ac_rfl
  calc
    (∫⁻ p, f p ∂(τ.prod volume)) = ∫⁻ p in ⋃ j : ℤ, cylinder j, f p ∂(τ.prod volume) := by
      rw [setLIntegral_congr full,Measure.restrict_univ]
    _ ≤ ∑' j : ℤ, ∫⁻ p in cylinder j, f p ∂(τ.prod volume) := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℤ, (weight j^2*‖B (radius j)‖ₑ)*L^2 := ENNReal.tsum_le_tsum hj
    _ = (∑' j : ℤ, weight j^2*‖B (radius j)‖ₑ)*L^2 := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul_left (radial_envelope_L1 hm hp) _

end ChaplyginBlowup.Dyadic
