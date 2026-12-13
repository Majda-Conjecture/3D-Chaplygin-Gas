import ChaplyginBlowup.RadialPowerEnvelope
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.SoundEulerRepresentation

/-! Recover the spatial derivative envelope of the physical correction on
the entire closed cylinder, including the endpoints of the old window. -/

noncomputable section
open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

theorem weighted_coordinate_gradient_le_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R err : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (herr : 0 ≤ err)
    (z : Space → E) (x : Space)
    (h : ∀ i : Fin 3, conjugatingWeight a R x*‖orderedDerivative [axis i] z x‖ ≤ err) :
    ‖fderiv ℝ z x‖ ≤ (3*err)*radialPowerEnvelope a R ‖x‖ := by
  have hχ := conjugatingWeight_pos a R x
  have hDir (i : Fin 3) : ‖fderiv ℝ z x (axis i)‖ ≤ err*radialPowerEnvelope a R ‖x‖ := by
    have h₁ : ‖fderiv ℝ z x (axis i)‖ ≤ err/conjugatingWeight a R x :=
      (le_div_iff₀ hχ).mpr ((mul_comm _ _).trans_le (h i))
    rw [div_eq_mul_inv] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (inverse_conjugatingWeight_le_radialPowerEnvelope ha hR x) herr)
  calc
    _ ≤ ∑ i : Fin 3, ‖fderiv ℝ z x (axis i)‖ := opNorm_le_sum_axis _
    _ ≤ ∑ _i : Fin 3, err*radialPowerEnvelope a R ‖x‖ := Finset.sum_le_sum fun i _ => hDir i
    _ = _ := by rw [Fin.sum_univ_three]; ring

private theorem projected_fderiv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : AcousticFibre →L[ℝ] E) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    {v : Space → AcousticFibre} {x : Space} (hv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun y => P (v y)) x‖ ≤ ‖fderiv ℝ v x‖ := by
  have hD : fderiv ℝ (fun y => P (v y)) x = P.comp (fderiv ℝ v x) :=
    (P.hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  have hOp : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P zero_le_one
    (fun y => by simpa only [one_mul] using hP y)
  rw [hD]
  exact (P.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hOp)

theorem weighted_velocity_correction_gradient_at_center {a R err : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (herr : 0 ≤ err) (v b : Space → AcousticFibre)
    (hv : DifferentiableAt ℝ v 0) (hb : DifferentiableAt ℝ b 0)
    (h : ∀ i : Fin 3, conjugatingWeight a R 0*‖orderedDerivative [axis i] (fun x => v x-b x) 0‖ ≤ err) :
    ‖fderiv ℝ (fun x => (v x).snd-(b x).snd) 0‖ ≤ 3*err := by
  let z (x : Space) := v x-b x
  have hp := projected_fderiv_norm_le (WithLp.sndL 2 ℝ ℝ Space)
    (fun y => WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y) (hv.sub hb)
  have hj := weighted_coordinate_gradient_le_radial ha hR herr z (0:Space) h
  have hzero : radialPowerEnvelope a R ‖(0:Space)‖ = 1 := by
    simp [radialPowerEnvelope]
  rw [hzero,mul_one] at hj
  exact hp.trans hj

/-- The profile increment and the final Newton correction pertain to the
same fields. A joint norm bound controls each of the velocity and sound
increments, with a factor of three from the three coordinate derivatives. -/
theorem exact_velocity_sound_radial_gradient {T a R err : ℝ} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hR : 0 < R) (herr : 0 ≤ err)
    (u base : Icc (0:ℝ) T → Space → AcousticFibre) (t : Icc (0:ℝ) T) (parent : Flow) (x : Space)
    (hu : DifferentiableAt ℝ (u t) x) (hb : DifferentiableAt ℝ (base t) x)
    (hp : DifferentiableAt ℝ (fun y => flowSoundField parent (t,y)) x)
    (B : ℝ) (hApprox : ‖fderiv ℝ (fun y => base t y-flowSoundField parent (t,y)) x‖ ≤ B)
    (hCorr : ∀ i : Fin 3, conjugatingWeight a R x*
      ‖orderedDerivative [axis i] (fun y => u t y-base t y) x‖ ≤ err) :
    let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT t) x).snd,
      fun t x => ((u (projIcc 0 T hT t) x).fst+1)⁻¹⟩
    ‖fderiv ℝ (fun y => flow.v t y-parent.v t y) x‖ ≤ B+(3*err)*radialPowerEnvelope a R ‖x‖ ∧
    ‖fderiv ℝ (fun y => (flow.ρ t y)⁻¹-(parent.ρ t y)⁻¹) x‖ ≤ B+(3*err)*radialPowerEnvelope a R ‖x‖ := by
  intro flow
  let v (y : Space) := u t y-flowSoundField parent (t,y)
  let v₀ (y : Space) := base t y-flowSoundField parent (t,y)
  let z (y : Space) := u t y-base t y
  have hId : v = fun y => v₀ y+z y := by
    funext y
    dsimp only [v,v₀,z]
    abel
  have hSum : ‖fderiv ℝ v x‖ ≤ B+(3*err)*radialPowerEnvelope a R ‖x‖ := by
    have h₀ : DifferentiableAt ℝ v₀ x := hb.sub hp
    have hz : DifferentiableAt ℝ z x := hu.sub hb
    rw [hId,fderiv_fun_add h₀ hz]
    exact (norm_add_le _ _).trans (add_le_add hApprox
      (weighted_coordinate_gradient_le_radial ha hR herr z x hCorr))
  have ht := projIcc_of_mem hT t.property
  have hv : (fun y => flow.v t y-parent.v t y) = fun y => (WithLp.sndL 2 ℝ ℝ Space) (v y) := by
    funext y
    change (u (projIcc 0 T hT t) y).snd-parent.v t y = _
    rw [ht] <;> rfl
  have hc : (fun y => (flow.ρ t y)⁻¹-(parent.ρ t y)⁻¹) = fun y => (WithLp.fstL 2 ℝ ℝ Space) (v y) := by
    funext y
    change (((u (projIcc 0 T hT t) y).fst+1)⁻¹)⁻¹-(parent.ρ t y)⁻¹ =
      (u t y).fst-((parent.ρ t y)⁻¹-1)
    rw [ht,inv_inv]
    ring
  rw [hv,hc]
  exact ⟨(projected_fderiv_norm_le (WithLp.sndL 2 ℝ ℝ Space) (fun y => WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y) (hu.sub hp)).trans hSum,
    (projected_fderiv_norm_le (WithLp.fstL 2 ℝ ℝ Space) (fun y => WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y) (hu.sub hp)).trans hSum⟩

end ChaplyginBlowup.Acoustic
