import ChaplyginBlowup.ManuscriptNewtonUniformFirstOrderCaps
import ChaplyginBlowup.ManuscriptNewtonPhysicalResidualSuprema

/-! Read the uniform, essential supremum, and radial-envelope caps
from one set of pointwise bounds for the actual physical trial. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

theorem manuscriptNewtonTrial_slabCaps_of_closedState
    {T d D A : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v) :
    let I := Icc (0:ℝ) T
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let J := velocityJacobian v
    let L := (5+(1+D)/d)*max D A
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      d ≤ c z ∧ c z ≤ D ∧ ‖v z‖ ≤ D ∧ ‖fderiv ℝ c z‖ ≤ A ∧ ‖fderiv ℝ v z‖ ≤ A ∧
        ‖J z‖ ≤ A ∧ |γ z| ≤ A) →
    (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ L) ∧
    (∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ D) ∧
    (∀ᵐ z ∂slabVolume T, ‖J z‖ ≤ A) ∧
    lpNorm J ⊤ (slabVolume T) ≤ A ∧ lpNorm γ ⊤ (slabVolume T) ≤ A ∧
    eLpNorm (momentumResidual ρ v) ⊤ (slabVolume T) ≤ ENNReal.ofReal (A*(1+D)+3*D*A) := by
  intro I ρ γ J L hCaps
  have hS : ∀ᵐ z ∂slabVolume T, z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hV : ∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ D := by
    filter_upwards [hS] with z hz
    exact (hCaps ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).2.2.1
  have hJ : ∀ᵐ z ∂slabVolume T, ‖J z‖ ≤ A := by
    filter_upwards [hS] with z hz
    exact (hCaps ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).2.2.2.2.2.1
  have hΓ : ∀ᵐ z ∂slabVolume T, ‖γ z‖ ≤ A := by
    filter_upwards [hS] with z hz
    rw [Real.norm_eq_abs]
    exact (hCaps ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).2.2.2.2.2.2
  have hLp {E : Type} [NormedAddCommGroup E] {f : SpaceTime → E}
      (hBound : ∀ᵐ z ∂slabVolume T, ‖f z‖ ≤ A) : lpNorm f ⊤ (slabVolume T) ≤ A := by
    by_cases hMeas : AEStronglyMeasurable f (slabVolume T)
    · rw [← toReal_eLpNorm hMeas]
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hBound)
      rwa [ENNReal.toReal_ofReal hA] at h
    · simpa only [lpNorm,if_neg hMeas] using hA
  have hDiff (z : SpaceTime) : DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z :=
    ⟨hc.differentiable one_ne_zero z,hv.differentiable one_ne_zero z⟩
  have hResidual := manuscriptPhysicalResiduals_essSup_le_of_first_derivatives (T := T)
    hd hD hD c v (fun z _ => hDiff z)
      (fun z hz => by
        obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_⟩ := hCaps ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2
        exact ⟨h₁,h₂,h₃,h₄,h₅⟩)
  refine ⟨?_,hV,hJ,hLp hJ,hLp hΓ,hResidual.1⟩
  intro t ht x i
  obtain ⟨hLo,hHi,hVel,hDc,hDv,_,_⟩ := hCaps ⟨t,Ioo_subset_Icc_self ht⟩ x
  have hSound : |c (t,x)-d| ≤ max D A := by
    rw [abs_of_nonneg (sub_nonneg.mpr hLo)]
    exact ((sub_le_self _ hd.le).trans hHi).trans (le_max_left _ _)
  exact @newtonFirstOrderCoefficients_le_of_state_and_derivatives c v (t,x) d D (max D A)
    hd (hDiff (t,x)).1 (hDiff (t,x)).2 hLo hVel hSound (hVel.trans (le_max_left _ _))
    (hDc.trans (le_max_right _ _)) (hDv.trans (le_max_right _ _)) i

end ChaplyginBlowup.Acoustic
