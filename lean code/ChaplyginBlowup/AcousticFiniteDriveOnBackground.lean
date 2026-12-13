import ChaplyginBlowup.AcousticFiniteDriveEstimate
import ChaplyginBlowup.AcousticDriveSymmetricTrace
import ChaplyginBlowup.AcousticDriveOperatorBounds

/-! On the closed finite-regularity background the same acoustic solution supplies
both the continuous trace operator and the radial-feedback estimate. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 12500000 in
theorem exists_acousticMassDrive_on_finite_background {d D ν : ℝ}
    (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) (c : ℝ → Space → ℝ) (v : ℝ → Space → Space),
        let τ := timeMeasure T
        let μ := τ.prod (volume : Measure Space)
        let c' : SpaceTime → ℝ := Function.uncurry c
        let v' : SpaceTime → Space := Function.uncurry v
        let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
        let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
        let P := massEstimateConstant
        ∀ (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t)),
        ContDiffOn ℝ 1 c' (Icc 0 T ×ˢ (univ : Set Space)) →
        ContDiffOn ℝ 1 v' (Icc 0 T ×ˢ (univ : Set Space)) →
        (∀ᵐ t ∂τ, ContDiff ℝ ∞ (c t) ∧ ContDiff ℝ ∞ (v t)) →
        Measurable c' → Measurable v' →
        ∀ {c₀ : ℝ}, 0 < c₀ → (∀ t x, c₀ ≤ c t x) →
        ∀ {C₀ V Kc Kv : ℝ≥0}, (∀ t x, |c t x| ≤ C₀) → (∀ t x, ‖v t x‖ ≤ V) →
        (∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) → (∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv) →
        ∀ {Lc Lv Ldc Ldv : ℝ≥0},
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s) →
        (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s) →
        (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
        MemLp γ ⊤ μ → MemLp (velocitySkew v') ⊤ μ →
        (∀ t ∈ Icc 0 T, ∀ x, d ≤ c t x ∧ c t x ≤ D ∧ ‖v t x‖ ≤ ν*c t x) →
        (∀ t ∈ Ioo 0 T, ∀ x, v t (-x) = -v t x) →
        ∀ B : ℝ → ℝ, AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
        (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c' (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ B ‖x‖) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (c t) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (v t) x‖ ≤ B ‖x‖) →
        (∀ᵐ z ∂μ, 0 < ‖z.2‖ → ‖velocitySkew v' z‖ ≤ B ‖z.2‖ ∧ |γ z| ≤ B ‖z.2‖) →
        let L₁ := eLpNorm B 1 (volume.restrict (Ioi 0))
        L₁ ≤ ENNReal.ofReal δ → ENNReal.ofReal C*((4+2*ENNReal.ofReal P)*L₁) ≤ (2:ℝ≥0∞)⁻¹ →
        ∃ S : SlabEnergy T →L[ℝ] Trace T EnergySpace,
          ‖S‖ ≤ (2*C*((c₀^2)⁻¹+P)*Real.sqrt T)*((C₀:ℝ)^2+1) ∧
          (∀ g : SlabEnergy T, ∃ Z : AcousticDriveSolution T hT c' v'
            (fun z => c' z^2*(g z).fst) (fun z => (g z).snd), Z.energyTrace = S g) ∧
          (∀ J : SpaceTime → Space, MemLp J 2 μ → ∀ Z : AcousticDriveSolution T hT c' v' 0 J,
            localEnergy τ Z.state.size ≤ (ENNReal.ofReal (2*C)*ENNReal.ofReal P)*sourceNorm τ J) ∧
          ∀ (g : SlabEnergy T) (J : SpaceTime → Space), MemLp J 2 μ →
            ∀ Z : AcousticDriveSolution T hT c' v' (fun z => c' z^2*(g z).fst) (fun z => (g z).snd+J z),
            (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy τ Z.state.size ≤
              ENNReal.ofReal (2*C)*((1+ENNReal.ofReal P)*(ENNReal.ofReal T)^(1/2:ℝ)*‖g‖ₑ+
                ENNReal.ofReal P*sourceNorm τ J) := by
  obtain ⟨δ,C,hδ,hC,hEstimate⟩ := acousticDrive_feedbackBound_finite_background hd hD hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT c v τ μ c' v' ρ γ P hc hv hCc hVc hSpatial hCm hVm c₀ hc₀ hMin C₀ V Kc Kv
    hC₀ hV hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv hSmall hγ hΩ
    hRange hOdd B hMono hB hDt hDx hSkew L₁ hEnv hFeedback
  have hρ₀ (t : ℝ) : 0 < ρ t 0 := inv_pos.mpr (hc₀.trans_le (hMin t 0))
  have hρm : Measurable (Function.uncurry ρ) := hCm.inv
  have hρ (t : ℝ) : AEMeasurable (ρ t) (volume : Measure Space) :=
    (((hc t).continuous.measurable).inv).aemeasurable
  have hHalf (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2 :=
    (hSmall t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  have ha : AEStronglyMeasurable (fun z => (c' z^2)⁻¹) μ :=
    (hCm.pow_const 2).inv.aestronglyMeasurable
  have hKa : ∀ᵐ z ∂μ, ‖(c' z^2)⁻¹‖ ≤ (c₀^2)⁻¹ := Eventually.of_forall fun z => by
    have hz : c₀ ≤ c' z := hMin z.1 z.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg (c' z)))]
    exact inv_anti₀ (sq_pos_of_pos hc₀) (pow_le_pow_left₀ hc₀.le hz 2)
  have hCp : 0 ≤ 2*C := mul_nonneg zero_le_two hC.le
  apply exists_acousticMassDrive_of_combined_energy hT hρ₀ hρ hHalf hCp
    massEstimateConstant_pos.le (inv_nonneg.mpr (sq_nonneg c₀))
    (fun z => (hc₀.trans_le (hMin z.1 z.2)).ne')
    hCm.aestronglyMeasurable (Eventually.of_forall fun z => hC₀ z.1 z.2) ha hKa
  · intro f J hf hJ
    have hInterior : Ioo 0 T ×ˢ (univ : Set Space) ⊆ Icc 0 T ×ˢ (univ : Set Space) :=
      Set.prod_mono Ioo_subset_Icc_self (fun _ h => h)
    obtain ⟨Z,_⟩ := exists_acousticDriveSolution_with_symmetricTrace_of_contDiffOne hT c v hc hv
      (hCc.mono hInterior) (hVc.mono hInterior) hCm hVm hc₀ hMin hC₀ hV hKc hKv
      hLc hLv hLdc hLdv hHalf hf hJ
    exact ⟨Z⟩
  · intro f F J Z hf hF hJ
    have he := hEstimate hT Z hρ₀ hρm hSmall hF hJ hf hγ hΩ hCm hCc hVc hSpatial
      hRange hOdd B hMono hB hDt hDx hSkew hEnv hFeedback
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using he

end ChaplyginBlowup.Acoustic
