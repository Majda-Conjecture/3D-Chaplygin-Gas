import ChaplyginBlowup.ManuscriptOffShellBackgroundGrowth
import ChaplyginBlowup.ManuscriptFixedBackgroundBudget
import ChaplyginBlowup.AllOrderSpatialTrace
import ChaplyginBlowup.ClosedSpatialTraceJetIdentity

/-! A finite physical residual budget can be evaluated on the actual
all-order traces of the trial, including the closed time endpoints. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

theorem exists_manuscriptNewtonResidualTraces_of_finite_budget {T d D : ℝ}
    (hT : 0 < T) (hd : 0 < d) (b : ℕ)
    (c : SpaceTime → ℝ) (v F : SpaceTime → Space)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (hcS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hvS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hFS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x)))
    (hF : ∀ (t : Icc (0:ℝ) T) x, F (t,x) = -(soundResidual v c (t,x)).1)
    (hRange : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc d D)
    (V V₁ : List Space → Trace T EnergySpace)
    (hV : ∀ j t, HasSpatialWeakDerivativesTo j (fun l => V l t))
    (hV₁ : ∀ j t, HasSpatialWeakDerivativesTo j (fun l => V₁ l t))
    (hV₀ : ∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x))
    (hV₁₀ : ∀ t, (V₁ [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0))
    (hVt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (V w)) (V₁ w t) (Icc 0 T) t)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let g (z : SpaceTime) := spatialOperatorEntries (velocityJacobian (momentumResidual ρ v) z)
    (∀ t, HasSpatialWeakDerivativesTo b (fun l => Γ l t)) →
    (∀ t, HasSpatialWeakDerivativesTo b (fun l => E l t)) →
    (∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T → (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ (t : Icc (0:ℝ) T), (t:ℝ) ∈ Ioo 0 T →
      (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x => g (t,x)) →
    ∃ (Γ' : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E' : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
      (∀ j t, HasSpatialWeakDerivativesTo j (fun l => Γ' l t)) ∧
      (∀ j t, HasSpatialWeakDerivativesTo j (fun l => E' l t)) ∧
      (∀ (t : Icc (0:ℝ) T), (Γ' [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) ∧
      (∀ (t : Icc (0:ℝ) T), (E' [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x => g (t,x)) ∧
      residualPairSobolevTraceSize b Γ' E' = residualPairSobolevTraceSize b Γ E := by
  intro ρ γ g hΓ hE hΓ₀ hE₀
  let P := max 2 (max D d⁻¹)
  have hP : 2 ≤ P := le_max_left _ _
  have hdp : d⁻¹ ≤ P := (le_max_right D d⁻¹).trans (le_max_right _ _)
  have hDp : D ≤ P := (le_max_left D d⁻¹).trans (le_max_right _ _)
  have hInv : P⁻¹ ≤ d := by
    simpa only [inv_inv] using
      (inv_le_inv₀ (zero_lt_two.trans_le hP) (inv_pos.mpr hd)).mpr hdp
  have hRange' (t : Icc (0:ℝ) T) x : c (t,x) ∈ Icc P⁻¹ P :=
    ⟨hInv.trans (hRange t x).1,(hRange t x).2.trans hDp⟩
  have hDiff (t : Icc (0:ℝ) T) x : DifferentiableAt ℝ c (t,x) ∧ DifferentiableAt ℝ v (t,x) :=
    ⟨hc.differentiable (by norm_num) _,hv.differentiable (by norm_num) _⟩
  have hz (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) :=
    energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hRes (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => (soundResidual v c (t,x)).1) := by
    have h : (fun x => (soundResidual v c (t,x)).1) = fun x => -F (t,x) :=
      funext fun x => neg_eq_iff_eq_neg.mp (hF t x).symm
    rw [h]
    exact (hFS t).neg
  let data := exists_manuscriptOffShellBackground_from_physicalTraces
  have hCanonical := @data.choose_spec.choose_spec.choose_spec.2.2.2 T P
    hT hP c v V V₁ hDiff hcS hz hRes hRange' hV hV₁ hV₀ hV₁₀ hVt
  let Γ' := hCanonical.choose
  let E' := hCanonical.choose_spec.choose
  have hFields := hCanonical.choose_spec.choose_spec
  rcases hFields with ⟨hΓ',hE',hΓ₀',hE₀',_⟩
  have hΓEq := closedSpatialTraceWords_agree_at_finite_order hT Γ' Γ γ b
    (hΓ' b) hΓ (fun t _ => hΓ₀' t) hΓ₀
  have hEEq := closedSpatialTraceWords_agree_at_finite_order hT E' E g b
    (hE' b) hE (fun t _ => hE₀' t) hE₀
  refine ⟨Γ',E',hΓ',hE',hΓ₀',hE₀',?_⟩
  apply ContinuousMap.ext
  intro t
  change Real.sqrt ((spatialSobolevTraceSize Γ' b t)^2+(spatialSobolevTraceSize E' b t)^2) =
    Real.sqrt ((spatialSobolevTraceSize Γ b t)^2+(spatialSobolevTraceSize E b t)^2)
  rw [spatialSobolevTraceSize_congr_of_eq_words hΓEq,spatialSobolevTraceSize_congr_of_eq_words hEEq]

end ChaplyginBlowup.Acoustic
