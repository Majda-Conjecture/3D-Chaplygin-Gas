import ChaplyginBlowup.JacobiBesselCoefficientTame
import ChaplyginBlowup.AcousticPhysicalFeedbackTame
import ChaplyginBlowup.AcousticPressureMultiplierContinuity
import ChaplyginBlowup.AcousticPressureBackgroundTrace

/-! The actual static Jacobi coefficients require one spatial derivative
of the velocity. The finite feedback estimate supplies this norm at
the fixed order and at the requested order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev
local notation "μ" => (volume : Measure Space)

set_option maxHeartbeats 9000000 in
theorem exists_finiteJacobiStaticCoefficient_wordLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T a R P : ℝ}, 0 < R → 2 ≤ P →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space) (k : ℕ), 0 < k →
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (k+2) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (k+1) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[μ] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[μ] fun x => γ (t,x)) →
    let H := weightedInverseBackgroundSobolevNorm k G Γ E
    let D := (max 1 R⁻¹)^(k+1)*acousticFeedbackDerivativeFactor a P k
    ∀ i j (t : I) (l : List (Fin 3)), l.length ≤ k →
      let f (x : Space) := jacobiBesselValueCoefficient a R v i (true,j) (t,x)
      MemLp (orderedDerivative (l.map axis) f) 2 μ ∧
      lpNorm (orderedDerivative (l.map axis) f) 2 μ ≤ K*D*((3:ℝ)^(k+1)*H) := by
  obtain ⟨C,hC,hFeedback⟩ := exists_physicalAcousticFeedback_spatialCoefficientNorm B
  obtain ⟨S,hS,hRead⟩ := exists_jacobiBesselCoefficient_perturbation_lpNorm_bound B
  refine ⟨S*C,mul_pos hS hC,?_⟩
  intro T a R P hR hP c γ v k hk I hRange hc hv hγ G Γ E hG hΓ hG₀ hΓ₀ H D i j t l hl f
  obtain ⟨hH,hN⟩ := pressureBackground_derivative_norms_of_SobolevTrace k G Γ E hG hΓ hG₀ hΓ₀ hv hc hγ
  let N := (3:ℝ)^(k+1)*H
  have hN₀ : 0 < N := mul_pos (by positivity) (zero_lt_one.trans_le hH)
  let Q (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
  obtain ⟨hV,hc₀,hγ₀⟩ := hN t
  have hSmall : (3:ℝ)^k*H ≤ N :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (zero_le_one.trans hH)
  have hNorm := hFeedback (a := a) hR hP hN₀ (t:ℝ) c γ v k hk (hv t) (hc t) (hγ t) (hRange t)
    hV (fun j hj => ⟨(hc₀ j hj).1,(hc₀ j hj).2.trans hSmall⟩)
    (fun j hj => ⟨(hγ₀ j hj).1,(hγ₀ j hj).2.trans hSmall⟩)
    Q staticPressureFeedbackMap (.inl ⟨rfl,rfl⟩) l hl
  have hQ : ContDiff ℝ ∞ Q := (pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    (a := a) hR 0 hv hc hγ G Γ (fun t l e hl => hG t l e (by omega))
    (fun t l e hl => hΓ t l e (by omega)) hG₀ hΓ₀).2.1 t
  have hQ' := (hilbertOperatorEntries B).contDiff.comp
    (hQ.sub (staticPressureFeedbackMap.contDiff.comp (conjugatingLogGradient_contDiff a hR)))
  have hr := hRead a R (t:ℝ) c v i (true,j) (l.map axis) hQ' hNorm.1
  simp only [Prod.fst,if_true,sub_zero] at hr
  exact ⟨hr.1,hr.2.trans ((mul_le_mul_of_nonneg_left hNorm.2 hS.le).trans_eq (by
    change S*(C*D*N) = (S*C)*D*N
    ring))⟩

end ChaplyginBlowup.Acoustic
