import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry
import ChaplyginBlowup.ManuscriptNewtonGeometryVariation
import ChaplyginBlowup.PreparedPacketCurvatureMargin

/-! Pass the low-order mass and signed-curvature increments to the
integrated Poincaré and coercivity data of the physical trial. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

/-- A uniform perturbation of the actual mass residual changes the
integrated spatial supremum by at most `T * δ`. -/
theorem abs_massIntegral_sub_le {T δ : ℝ} (hT : 0 ≤ T)
    (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space) :
    let m₀ := relativeMassResidual (fun z => (c₀ z)⁻¹) v₀
    let m := relativeMassResidual (fun z => (c z)⁻¹) v
    let S₀ (t : ℝ) := lpNorm (fun x => m₀ (t,x)) ⊤ (volume : Measure Space)
    let S (t : ℝ) := lpNorm (fun x => m (t,x)) ⊤ (volume : Measure Space)
    (∀ t ∈ Icc 0 T, MemLp (fun x => m₀ (t,x)) ⊤ (volume : Measure Space)) →
    (∀ t ∈ Icc 0 T, MemLp (fun x => m (t,x)) ⊤ (volume : Measure Space)) →
    IntervalIntegrable S₀ volume 0 T → IntervalIntegrable S volume 0 T →
    (∀ t ∈ Icc 0 T, ∀ x, |m (t,x)-m₀ (t,x)| ≤ δ) →
    |ManuscriptNewtonTrialLowGeometry.massIntegral T c v -
      ManuscriptNewtonTrialLowGeometry.massIntegral T c₀ v₀| ≤ T*δ := by
  intro m₀ m S₀ S h₀ h₁ hS₀ hS hδ
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 ⟨le_rfl,hT⟩ 0)
  have hSlice (t : ℝ) (ht : t ∈ Icc 0 T) : |S t-S₀ t| ≤ δ := by
    let f : Space → ℝ := fun x => m (t,x)
    let g : Space → ℝ := fun x => m₀ (t,x)
    have hfg := (h₁ t ht).sub (h₀ t ht)
    have hBound : eLpNorm (f-g) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal δ :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x =>
        by simpa only [Pi.sub_apply,Real.norm_eq_abs,f,g] using hδ t ht x)
    have hNorm : lpNorm (f-g) ⊤ (volume : Measure Space) ≤ δ := by
      rw [← toReal_eLpNorm hfg.aestronglyMeasurable]
      simpa only [ENNReal.toReal_ofReal hδ₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
    have hForward := (lpNorm_le_lpNorm_add_lpNorm_sub' (f := f) (h₀ t ht) (by simp)).trans
      (add_le_add le_rfl hNorm)
    have hBackward := (lpNorm_le_lpNorm_add_lpNorm_sub (f := g) (h₁ t ht) (by simp)).trans
      (add_le_add le_rfl hNorm)
    change |lpNorm f ⊤ (volume : Measure Space)-lpNorm g ⊤ (volume : Measure Space)| ≤ δ
    rw [abs_le]
    constructor <;> linarith only [hForward,hBackward]
  change |(∫ t in 0..T, S t)-(∫ t in 0..T, S₀ t)| ≤ T*δ
  rw [← intervalIntegral.integral_sub hS hS₀]
  calc
    _ ≤ ∫ t in 0..T, |S t-S₀ t| := intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ _ in 0..T, δ :=
      intervalIntegral.integral_mono_on hT (hS.sub hS₀).abs intervalIntegrable_const hSlice
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

/-- The trial retains the Poincaré and one-sided curvature margins if the
physical mass integral and the physical curvature increment fit the
reserves of the prepared profile. -/
theorem preparedNewtonTrial_coercivity_margin {T η K δ : ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hη₈ : η < 1/8) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space)
    (hMass : ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ η)
    (hReserve : (K+δ)*T^2/Real.pi^2 ≤ 1-3*η) :
    let ρ₀ (z : SpaceTime) := (c₀ z)⁻¹
    let ρ (z : SpaceTime) := (c z)⁻¹
    let M := ManuscriptNewtonTrialLowGeometry.massIntegral T c v
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ₀ v₀ z q,q⟫ ≤ K*‖q‖^2) →
    (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z-jacobiCurvature ρ₀ v₀ z‖ ≤ δ) →
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ (K+δ)*‖q‖^2) ∧
    2*η ≤ 1-((K+δ)*T^2/Real.pi^2)*Real.exp M ∧ (T/Real.pi)*Real.exp (M/2) ≤ T := by
  intro ρ₀ ρ M hBase hVariation
  refine ⟨?_,preparedPacket_curvature_margin hT hη hη₈ (add_nonneg hK hδ) hMass hReserve⟩
  filter_upwards [hBase,hVariation] with z hz₀ hz q
  exact effectiveJacobiCurvature_add_margin hz₀ hz q

end ChaplyginBlowup.Acoustic
