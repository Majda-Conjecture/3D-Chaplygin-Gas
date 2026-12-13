import ChaplyginBlowup.SpatialJacobianEntriesSobolevTrace
import ChaplyginBlowup.RelativeMassResidualSobolevTrace

/-! Assemble the actual mass residual and momentum derivative used by
the manuscript's off-shell right-inverse estimate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
theorem exists_spatialSobolevTrace_pointwise_linearMap
    {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {T : ℝ} (A : K →L[ℝ] L)
    (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) :
    ∃ V : List Space → Trace T (HilbertSpatialL2 L),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) ∧
      (∀ t, (V [] t : Space → L) =ᵐ[volume] fun x => A (U [] t x)) ∧
      ∀ m, ‖spatialSobolevTraceSize V m‖ ≤ (2:ℝ)^m*‖A‖*‖spatialSobolevTraceSize U m‖ := by
  let F := A.compLpL 2 (volume : Measure Space)
  let V (w : List Space) := F.compLeftContinuous ℝ (Icc 0 T) (U w)
  refine ⟨V,fun m t w e hw => IsSpatialWeakDerivative.compLpL (hU m t w e hw) A,?_,?_⟩
  · intro t
    exact A.coeFn_compLpL (U [] t)
  · intro m
    have hF : ‖F‖ ≤ ‖A‖ := A.norm_compLpL_le
    exact (norm_spatialSobolevTraceSize_map_le m F U).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
        (by positivity)).trans_eq (by ring))

set_option maxHeartbeats 26000000 in
theorem exists_manuscriptOffShellBackgroundTraces_from_soundResidual :
    ∃ Cγ Ce : ℝ, 0 < Cγ ∧ 0 < Ce ∧
      ∀ {T P : ℝ}, 0 ≤ T → 2 ≤ P →
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space)
        (U F : List Space → Trace T EnergySpace),
      (∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x)) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
      (∀ (t : Icc (0:ℝ) T), ContDiff ℝ ∞ (fun x : Space => (soundResidual v c (t,x)).1)) →
      (∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x)) →
      (∀ t, (F [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1)) →
      let H (n : ℕ) := (2:ℝ)^n*(P^(4*(n+1))*Real.exp (8*((n:ℝ)+1)^3))*(3:ℝ)^n
      ∃ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
        (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Γ w t)) ∧
        (∀ m t, HasSpatialWeakDerivativesTo m (fun w => E w t)) ∧
        (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume]
          fun x => relativeMassResidual (fun z => (c z)⁻¹) v (t,x)) ∧
        (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume]
          fun x => spatialOperatorEntries (velocityJacobian (momentumResidual (fun z => (c z)⁻¹) v) (t,x))) ∧
        (∀ m, ‖spatialSobolevTraceSize E m‖ ≤ (2:ℝ)^m*Ce*((2:ℝ)^(m+1)*‖spatialSobolevTraceSize F (m+1)‖)) ∧
        ∀ {b n : ℕ}, 3 ≤ b → b ≤ n →
          ‖spatialSobolevTraceSize Γ n‖ ≤ Cγ*(2:ℝ)^(3*n)*H n*
            ((1+(2:ℝ)^b*‖spatialSobolevTraceSize U b‖)*((2:ℝ)^n*‖spatialSobolevTraceSize F n‖)+
              ((2:ℝ)^n*‖spatialSobolevTraceSize U n‖)*((2:ℝ)^b*‖spatialSobolevTraceSize F b‖)) := by
  obtain ⟨Cγ,hCγ,hΓ⟩ := exists_relativeMassResidualTrace_of_soundResidual
  obtain ⟨Ce,hCe,hE⟩ := exists_spatialJacobianEntries_sobolevTrace
  refine ⟨Cγ,Ce,hCγ,hCe,?_⟩
  intro T P hT hP c v U F hcd hc he hRange hU hF hU₀ hF₀ H
  let Fst : AcousticFibre →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ Space
  let Snd : AcousticFibre →L[ℝ] Space := WithLp.sndL 2 ℝ ℝ Space
  have hFst : ‖Fst‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    simpa only [Fst,WithLp.fstL_apply,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) u
  have hSnd : ‖Snd‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    simpa only [Snd,WithLp.sndL_apply,one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u
  obtain ⟨Z,hZ,hZ₀,hZN⟩ := exists_spatialSobolevTrace_pointwise_linearMap Fst U hU
  obtain ⟨S,hS,hS₀,hSN⟩ := exists_spatialSobolevTrace_pointwise_linearMap Fst F hF
  obtain ⟨M,hM,hM₀,hMN⟩ := exists_spatialSobolevTrace_pointwise_linearMap Snd F hF
  have hZc (t : Icc (0:ℝ) T) : (Z [] t : Space → ℝ) =ᵐ[volume] fun x => c (t,x)-1 := by
    filter_upwards [hZ₀ t,hU₀ t] with x hx hz
    rw [hx,hz]
    rfl
  have hSc (t : Icc (0:ℝ) T) : (S [] t : Space → ℝ) =ᵐ[volume] fun x => (soundResidual v c (t,x)).2 := by
    filter_upwards [hS₀ t,hF₀ t] with x hx hh
    rw [hx,hh]
    rfl
  have hMe (t : Icc (0:ℝ) T) : (M [] t : Space → Space) =ᵐ[volume] fun x => (soundResidual v c (t,x)).1 := by
    filter_upwards [hM₀ t,hF₀ t] with x hx hh
    rw [hx,hh]
    rfl
  obtain ⟨Γ,hΓw,hΓ₀,hΓN⟩ := hΓ hT hP c v Z S hc hRange hZ hS hZc hSc
  obtain ⟨E,hEw,hE₀,hEN⟩ := hE (fun t x => (soundResidual v c (t,x)).1) M he hM hMe
  have hBound {A a : ℝ} (m : ℕ) (hA : 0 ≤ A) (ha : a ≤ 1) :
      (2:ℝ)^m*a*A ≤ (2:ℝ)^m*A := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) hA).trans_eq (by ring)
  have hZ' (m : ℕ) : ‖spatialSobolevTraceSize Z m‖ ≤ (2:ℝ)^m*‖spatialSobolevTraceSize U m‖ :=
    (hZN m).trans (hBound m (norm_nonneg _) hFst)
  have hS' (m : ℕ) : ‖spatialSobolevTraceSize S m‖ ≤ (2:ℝ)^m*‖spatialSobolevTraceSize F m‖ :=
    (hSN m).trans (hBound m (norm_nonneg _) hFst)
  have hM' (m : ℕ) : ‖spatialSobolevTraceSize M m‖ ≤ (2:ℝ)^m*‖spatialSobolevTraceSize F m‖ :=
    (hMN m).trans (hBound m (norm_nonneg _) hSnd)
  refine ⟨Γ,E,hΓw,hEw,hΓ₀,?_,?_,?_⟩
  · intro t
    filter_upwards [hE₀ t] with x hx
    rw [hx,velocityJacobian_momentumResidual_inv_sound_eq_soundResidual t (hcd t)]
  · intro m
    exact (hEN m).trans (mul_le_mul_of_nonneg_left (hM' (m+1)) (by positivity))
  · intro b n hb hbn
    refine (hΓN hb hbn).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by
      dsimp only [H]
      have hp : 0 ≤ P := by linarith only [hP]
      positivity))
    · exact mul_le_mul (add_le_add le_rfl (hZ' b)) (hS' n) (norm_nonneg _) (by positivity)
    · exact mul_le_mul (hZ' n) (hS' b) (norm_nonneg _) (by positivity)

end ChaplyginBlowup.Acoustic
