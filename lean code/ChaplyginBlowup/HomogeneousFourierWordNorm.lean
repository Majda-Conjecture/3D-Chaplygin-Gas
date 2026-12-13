import ChaplyginBlowup.WeakFourierDerivatives
import ChaplyginBlowup.HarmonicScaling

/-! The homogeneous Fourier multiplier is identified with the actual
array of all ordered Cartesian weak derivatives. -/

noncomputable section

open scoped RealInnerProductSpace

open Finset Filter MeasureTheory FourierTransform
open scoped FourierTransform

namespace ChaplyginBlowup.Sobolev

local notation "μ" => (volume : Measure Space)

private theorem orderedSymbol_norm_sq_sum (x : Space) (k : ℕ) :
    (∑ I : Fin k → Fin 3, ‖∏ j : Fin k, ((x (I j) : ℝ) : ℂ)*Complex.I‖^2) =
      (‖x‖^2)^k := by
  calc
    _ = ∑ I : Fin k → Fin 3, ∏ j : Fin k, ‖x (I j)‖^2 := by
      apply sum_congr rfl
      intro I _
      rw [Complex.norm_prod,← prod_pow]
      simp only [Complex.norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    _ = ∏ _j : Fin k, ∑ i : Fin 3, ‖x i‖^2 :=
      (Fintype.prod_sum (fun (_ : Fin k) (i : Fin 3) => ‖x i‖^2)).symm
    _ = _ := by rw [← PiLp.norm_sq_eq_of_L2]; simp

set_option maxHeartbeats 8000000 in
theorem fourier_homogeneous_wordNorm (k : ℕ) (U : List Space → SpatialL2)
    (hU : HasSpatialWeakDerivativesTo k U) :
    let F (ξ : Space) := ‖ξ‖^k*‖(𝓕 (U [])) ξ‖
    MemLp F 2 μ ∧
      (((2*Real.pi)^k)*lpNorm F 2 μ)^2 =
        ∑ I : Fin k → Fin 3, ‖U (List.ofFn (fun j => axis (I j)))‖^2 := by
  intro F
  let a := (2*Real.pi)^k
  have ha : 0 < a := pow_pos (mul_pos zero_lt_two Real.pi_pos) _
  let W (I : Fin k → Fin 3) := 𝓕 (U (List.ofFn (fun j => axis (I j))))
  let Q (ξ : Space) := ∑ I : Fin k → Fin 3, ‖W I ξ‖^2
  have hW (I : Fin k → Fin 3) : Integrable (fun ξ => ‖W I ξ‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (W I)).1).mp (Lp.memLp (W I))
  have hQ : Integrable Q μ := integrable_finsetSum univ fun I _ => hW I
  have hWord : ∀ᵐ ξ ∂μ, ∀ I : Fin k → Fin 3,
      W I ξ = (∏ j : Fin k, (((((2*Real.pi) • ξ) (I j) : ℝ) : ℂ))*Complex.I)*(𝓕 (U [])) ξ :=
    ae_all_iff.2 fun I => fourier_weakDerivative_word_ae le_rfl U hU I
  have hPoint : ∀ᵐ ξ ∂μ, Q ξ = a^2*(F ξ)^2 := by
    filter_upwards [hWord] with ξ hξ
    let x : Space := (2*Real.pi) • ξ
    let z : ℂ := (𝓕 (U [])) ξ
    have he (I : Fin k → Fin 3) : W I ξ = (∏ j : Fin k, ((x (I j) : ℝ) : ℂ)*Complex.I)*z :=
      hξ I
    simp only [Q,he,Complex.norm_mul,mul_pow,← sum_mul]
    rw [orderedSymbol_norm_sq_sum]
    dsimp only [x,a,F,z]
    have hScale : (((2*Real.pi)*‖ξ‖)^2)^k = ((2*Real.pi)^k)^2*(‖ξ‖^k)^2 := calc
      _ = (((2*Real.pi)*‖ξ‖)^k)^2 := by simp only [← pow_mul, Nat.mul_comm 2 k]
      _ = _ := by rw [mul_pow (2*Real.pi) ‖ξ‖ k, mul_pow]
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg zero_le_two Real.pi_pos.le),hScale]
    simp only [mul_pow, mul_assoc]
  have hQI : Q =ᵐ[μ] fun ξ => a^2*(F ξ)^2 := hPoint
  have hFint : Integrable (fun ξ => (F ξ)^2) μ := by
    apply ((hQ.congr hQI).const_mul (a^2)⁻¹).congr
    filter_upwards with ξ
    change (a^2)⁻¹*(a^2*(F ξ)^2) = _
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 ha.ne'),one_mul]
  have hFmeas : AEStronglyMeasurable F μ :=
    (continuous_norm.pow k).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 (U []))).norm
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq hFmeas).mpr hFint
  refine ⟨hF,?_⟩
  rw [mul_pow,LocalHarmonic.lpNorm_sq_eq_integral_sq _ hF,← integral_const_mul,
    ← integral_congr_ae hQI]
  unfold Q
  rw [integral_finsetSum _ (fun I _ => hW I)]
  apply sum_congr rfl
  intro I _
  calc
    _ = ‖W I‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    _ = _ := congrArg (fun z : ℝ => z^2) (Lp.norm_fourier_eq _)

end ChaplyginBlowup.Sobolev
