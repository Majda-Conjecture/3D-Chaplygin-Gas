import ChaplyginBlowup.SlabPointwiseAlgebra
import ChaplyginBlowup.JacobiTraceBounds
import ChaplyginBlowup.TimeVelocityReflection
import ChaplyginBlowup.TimeSobolevCalculus

/-! The exact ordinary-source velocity trace bound in the Bochner labels. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.TimeSobolev

/-- A physical coefficient bound transfers to the actual Bochner operator norm. -/
theorem slabCoefficient_norm_le {T C : ℝ} (hC : 0 ≤ C)
    {A : ℝ × Space → Space →L[ℝ] Space} {J : SlabEndomorphism T}
    (hJ : ActsAsSlabCoefficient J A)
    (hb : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), ‖A (t,a)‖ ≤ C) :
    ‖J‖ ≤ C := by
  apply J.opNorm_le_bound hC
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hJ u,hb] with t hT hCt
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hT,hCt] with a ha hCa
  rw [ha]
  exact (A (t,a)).le_of_opNorm_le hCa _

end ChaplyginBlowup.TimeSobolev

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 1300000 in
/-- Recover the velocity norm from the two original displacement estimates. -/
theorem jacobiLabelVelocity_norm_le {T a A κ G : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (M J : SlabEndomorphism T) (hJ : ‖J‖ ≤ A) (z : Graph T SpatialL2)
    (hValue : ‖M z.fst‖ ≤ a * ‖M z.snd‖)
    (hDeriv : ‖M z.snd‖ ≤ (a / κ) * G) :
    ‖M z.snd - J (M z.fst)‖ ≤ (1 + A * a) * (a / κ) * G := by
  have hJV : ‖J (M z.fst)‖ ≤ A * ‖M z.fst‖ := J.le_of_opNorm_le hJ _
  calc
    _ ≤ ‖M z.snd‖ + ‖J (M z.fst)‖ := norm_sub_le _ _
    _ ≤ ‖M z.snd‖ + A * (a * ‖M z.snd‖) :=
      add_le_add le_rfl (hJV.trans (mul_le_mul_of_nonneg_left hValue hA))
    _ = (1 + A * a) * ‖M z.snd‖ := by ring
    _ ≤ (1 + A * a) * ((a / κ) * G) :=
      mul_le_mul_of_nonneg_left hDeriv (by positivity)
    _ = _ := by ring


set_option maxHeartbeats 1800000 in
/-- The actual continuous trace of the ordinary-source velocity graph
obeys the manuscript's time, residual, drift, and coercivity factors. -/
theorem ordinaryJacobiLabel_trace_le {T κ R A K : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (M J Γ B P : SlabEndomorphism T) (hJ : ‖J‖ ≤ A) (hDrift : ‖J - Γ‖ + ‖B‖ ≤ K)
    (hP : ‖P‖ ≤ 1) (hRefl : ∀ v : TimeL2 T SpatialL2, ‖v - (2 : ℝ) • P v‖ = ‖v‖)
    (z : Graph T SpatialL2) (r : H1 (E := SpatialL2) T) (g : TimeL2 T SpatialL2)
    (hValue : ‖M z.fst‖ ≤ (T / Real.pi * Real.exp (R / 2)) * ‖M z.snd‖)
    (hDeriv : ‖M z.snd‖ ≤ (T / Real.pi * Real.exp (R / 2) / κ) * ‖g‖)
    (hVel : (r : Graph T SpatialL2).fst = M z.snd - J (M z.fst))
    (hEq : let u := (r : Graph T SpatialL2).fst
      (r : Graph T SpatialL2).snd =
        P g + ((J - Γ) u - (2 : ℝ) • P ((J - Γ) u)) + P (B u)) :
    ‖trace hT r‖ ≤
      2 * (Real.sqrt T / κ * Real.exp R * (1 + T * A) * (1 + T * K) * ‖g‖) := by
  let a := T / Real.pi * Real.exp (R / 2)
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hT.le Real.pi_pos.le) (Real.exp_pos _).le
  have hU : ‖(r : Graph T SpatialL2).fst‖ ≤ (1 + A * a) * (a / κ) * ‖g‖ := by
    rw [hVel]
    exact jacobiLabelVelocity_norm_le ha hA M J hJ z hValue hDeriv
  have hD : ‖(r : Graph T SpatialL2).snd‖ ≤ ‖g‖ + K * ‖(r : Graph T SpatialL2).fst‖ := by
    rw [hEq]
    exact (ordinaryVelocityDerivative_norm_le P (J - Γ) B hP hRefl (r : Graph T SpatialL2).fst g).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hDrift (norm_nonneg _)))
  exact jacobi_trace_bound hT hκ hκ₁ hR hA hK (norm_nonneg _) hU hD (trace_norm_le hT r)


/-- Coercivity in the mass-scaled displacement norm gives the manuscript's
coercivity constant in the norm of the actual Piola time derivative. -/
theorem jacobiPiola_coercivity_bound {a A κ C X D V Q : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hκ : 0 < κ) (hC : 0 < C)
    (hD : 0 ≤ D)
    (hVal : X ≤ a * D) (hVel : V ≤ D + A * X)
    (hInv : Q ≤ C * V) (hQ : 0 ≤ Q) {B : ℝ} (hB : κ * D ^ 2 ≤ B) :
    (κ / (C ^ 2 * (1 + a * A) ^ 2)) * Q ^ 2 ≤ B := by
  let L := C * (1 + a * A)
  have hL : 0 < L := mul_pos hC (by positivity)
  have hV' : V ≤ (1 + a * A) * D := calc
    _ ≤ D + A * X := hVel
    _ ≤ D + A * (a * D) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hVal hA)
    _ = _ := by ring
  have hQ' : Q ≤ L * D := hInv.trans ((mul_le_mul_of_nonneg_left hV' hC.le).trans_eq (by
    dsimp only [L]; ring))
  have hSq : Q ^ 2 ≤ L ^ 2 * D ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ hQ (mul_nonneg hL.le hD)).mpr hQ'
  change κ / (C ^ 2 * (1 + a * A) ^ 2) * Q ^ 2 ≤ B
  rw [← mul_pow]
  change κ / L ^ 2 * Q ^ 2 ≤ B
  calc
    _ ≤ (κ / L ^ 2) * (L ^ 2 * D ^ 2) :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    _ = κ * D ^ 2 := by field_simp [hL.ne']
    _ ≤ B := hB

end ChaplyginBlowup.Acoustic
