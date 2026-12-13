import ChaplyginBlowup.AcousticPhysicalFeedbackTame
import ChaplyginBlowup.AcousticPressureBackgroundTrace

/-! Coefficient derivatives of the actual acoustic feedback, after
subtracting the fixed logarithmic weight part. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 18500000 in
/-- Read the physical feedback coefficient derivatives through each
positive retained order on the original closed slab. -/
theorem exists_physicalFeedbackCoefficientWords_of_finite_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R P : ℝ}, 0 < R → 2 ≤ P → ∀ (m : ℕ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t)) →
    (∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : I → Space → AcousticFibre →L[ℝ] AcousticFibre),
    (∀ t, ContDiff ℝ ∞ (Q t)) →
    (∀ t,
      (Q t = (fun x => weightedKineticPressureFeedback a R c v (t,x)) ∧ M = staticPressureFeedbackMap) ∨
      (Q t = (fun x => weightedKineticScalarFeedback a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap) ∨
      (Q t = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) ∧ M = staticScalarFeedbackMap)) →
    let A (j : ℕ) := C*((max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j)*
      ((3:ℝ)^(j+1)*weightedInverseBackgroundSobolevNorm j B Γ E)
    ∀ j : ℕ, 0 < j → j ≤ m → 0 < A j ∧ ∀ t : I,
      let F (l : List Space) := orderedDerivative l (fun x => hilbertOperatorEntries basis
        (Q t x-M (conjugatingLogGradient a R x)))
      (∀ l, l.length ≤ j → MemLp (F l) 2 (volume : Measure Space)) ∧
      ∀ l : List (Fin 3), l.length ≤ j → lpNorm (F (l.map axis)) 2 volume ≤ A j := by
  obtain ⟨C,hC,hCoef⟩ := exists_physicalAcousticFeedback_spatialCoefficientNorm basis
  refine ⟨C,hC,?_⟩
  intro T a R P hR hP m c γ v I hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀ M Q hQ hForm A j hj hjm
  let N := (3:ℝ)^(j+1)*weightedInverseBackgroundSobolevNorm j B Γ E
  have hBg := pressureBackground_derivative_norms_of_SobolevTrace j B Γ E
    (fun t l e hl => hB t l e (by omega)) (fun t l e hl => hΓ t l e (by omega)) hB₀ hΓ₀ hv hc hγ
  have hN : 0 < N := mul_pos (by positivity) (zero_lt_one.trans_le hBg.1)
  have hA : 0 < A j := by
    change 0 < C*((max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j)*N
    unfold acousticFeedbackDerivativeFactor
    positivity
  refine ⟨hA,?_⟩
  intro t F
  have hScale : (3:ℝ)^j*weightedInverseBackgroundSobolevNorm j B Γ E ≤ N :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      (zero_le_one.trans hBg.1)
  obtain ⟨hV,hC',hG⟩ := hBg.2 t
  have hWord (l : List (Fin 3)) (hl : l.length ≤ j) :
      MemLp (F (l.map axis)) 2 (volume : Measure Space) ∧ lpNorm (F (l.map axis)) 2 volume ≤ A j :=
    hCoef (a := a) hR hP hN t c γ v j hj (hv t) (hc t) (hγ t) (hRange t)
      hV (fun k hk => ⟨(hC' k hk).1,(hC' k hk).2.trans hScale⟩)
      (fun k hk => ⟨(hG k hk).1,(hG k hk).2.trans hScale⟩) (Q t) M (hForm t) l hl
  have hSmooth : ContDiff ℝ ∞ (fun x => hilbertOperatorEntries basis
      (Q t x-M (conjugatingLogGradient a R x))) :=
    (hilbertOperatorEntries basis).contDiff.comp ((hQ t).sub
      (M.contDiff.comp (conjugatingLogGradient_contDiff a hR)))
  exact ⟨orderedDerivative_memLp_of_spatial_coordinates hSmooth (fun l hl => (hWord l hl).1),
    fun l hl => (hWord l hl).2⟩

end ChaplyginBlowup.Acoustic
