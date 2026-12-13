import ChaplyginBlowup.LagrangianNormalisedPairing
import ChaplyginBlowup.LagrangianPiolaWeakForm
import ChaplyginBlowup.LagrangianTestPullback
import ChaplyginBlowup.LagrangianNormalisedTest
import ChaplyginBlowup.SlabMassCompactSupport
import ChaplyginBlowup.TimeBochnerWeakDerivative

/-! The Bochner time trace of the actual weak material equation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1300000 in
/-- An actual weak material equation for an (L²) velocity remainder yields
its normalised Bochner (H¹) graph, with both components given by pullback. -/
theorem normalisedVelocity_H1_of_weak {T : ℝ} (hT : 0 < T)
    {O U : TopologicalSpace.Opens SpaceTime} {X Y v : SpaceTime → Space}
    {ρ γ : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O) (hY : ContDiffOn ℝ ∞ Y U)
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hXY : MapsTo (flowLift X) O U) (hYX : MapsTo (flowLift Y) U O)
    (hLeft : ∀ z ∈ O, flowLift Y (flowLift X z) = z)
    (hRight : ∀ z ∈ U, flowLift X (flowLift Y z) = z)
    (hFlow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    (hOs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O) (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    {C : ℝ} (hC : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ y ≤ C)
    {r F : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ))
    (hF : MemLp F 2 (slabMassMeasure T ρ))
    (hWeak : ∀ ψ : 𝓓(U, Space),
      (∫ y, ⟪r y, materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y⟫
        ∂slabMassMeasure T ρ) + (∫ y, ⟪F y, ψ y⟫ ∂slabMassMeasure T ρ) = 0) :
    let normalise (f : SpaceTime → Space) (z : SpaceTime) :=
      Real.sqrt (lagrangianMass X ρ z) • f (flowLift X z)
    ∃ w : H1 (E := SpatialL2) T,
      ((w : Graph T SpatialL2).fst : ℝ → SpatialL2) =ᵐ[timeMeasure T] l2Slice volume (normalise r) ∧
      ((w : Graph T SpatialL2).snd : ℝ → SpatialL2) =ᵐ[timeMeasure T] l2Slice volume (normalise F) := by
  intro normalise
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  let μ := slabMassMeasure T ρ
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hSae : ∀ᵐ z ∂slabVolume T, z ∈ S := ae_restrict_mem hSm
  have hμae : ∀ᵐ y ∂μ, y ∈ S :=
    (withDensity_absolutelyContinuous (slabVolume T) (ENNReal.ofReal ∘ ρ)).ae_le hSae
  have hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn O.isOpen hX hρ.continuousOn hXY).mono hOs).aemeasurable hSm
  have hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z := hSae.mono fun z hz => hw z (hOs hz)
  have hmr : MemLp (normalise r) 2 ((timeMeasure T).prod (volume : Measure Space)) :=
    (slabVolume_eq_prod T) ▸ (sqrtMassVelocity_energy hpres hwm hwp hr).1
  have hmF : MemLp (normalise F) 2 ((timeMeasure T).prod (volume : Measure Space)) :=
    (slabVolume_eq_prod T) ▸ (sqrtMassVelocity_energy hpres hwm hwp hF).1
  have hH1 := l2Slice_mem_H1_of_tensor_test hT hmr hmF (by
    intro φ e he
    obtain ⟨e₀, he, hec, hes⟩ := he
    let φ' : 𝓓(timeInterior T, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
    have hφ' (t : ℝ) : φ' t = deriv (φ : ℝ → ℝ) t := by
      change (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : 𝓓(timeInterior T, ℝ)) t = _
      rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
        (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv]
    obtain ⟨ψ, hψ⟩ := exists_tensorPhysicalTest hX hY hρ hXY hYX hLeft hRight hOs hw φ hes hec
    obtain ⟨ψ', hψ'⟩ := exists_tensorPhysicalTest hX hY hρ hXY hYX hLeft hRight hOs hw φ' hes hec
    have ht (y : SpaceTime) (hy : y ∈ S) : flowLift Y y ∈ O :=
      hOs ⟨hy.1, mem_univ _⟩
    have hEq : (fun y => materialDerivative v (ψ : SpaceTime → Space) y + (γ y / 2) • ψ y)
        =ᵐ[μ] (ψ' : SpaceTime → Space) := by
      filter_upwards [hμae] with y hy
      let z := flowLift Y y
      have hz : z ∈ O := ht y hy
      have hxy : flowLift X z = y := hRight y (hUs hy)
      have hXt := inverseSqrtMass_tensorTest_derivative O.isOpen U.isOpen hX hv hρ
        ψ.contDiff.contDiffOn hXY hFlow hMass hψ
        (t := z.1) (a := z.2) hz (hw z hz)
        ((φ.contDiff.differentiable (by simp)).differentiableAt)
      change materialDerivative v (ψ : SpaceTime → Space) (flowLift X z) +
        (γ (flowLift X z) / 2) • ψ (flowLift X z) =
          ((Real.sqrt (lagrangianMass X ρ z))⁻¹ * deriv (φ : ℝ → ℝ) z.1) • e₀ z.2 at hXt
      have hψz := hψ' hz
      change ψ' (flowLift X z) =
          ((Real.sqrt (lagrangianMass X ρ z))⁻¹ * φ' z.1) • e₀ z.2 at hψz
      rw [hφ' z.1, ← hXt, hxy] at hψz
      exact hψz.symm
    have hWeak' := hWeak ψ
    rw [integral_congr_ae (hEq.mono fun y hy => congrArg (fun z : Space => ⟪r y, z⟫) hy)] at hWeak'
    have hiR := integrable_inner_of_memLp hr
      (memLp_slabMass_of_compactSupport hC ψ'.contDiff.continuous ψ'.hasCompactSupport)
    have hiF := integrable_inner_of_memLp hF
      (memLp_slabMass_of_compactSupport hC ψ.contDiff.continuous ψ.hasCompactSupport)
    have hR := normalisedTensor_pairing hpres hwm hwp r ψ' (φ' : ℝ → ℝ) e₀
      (hSae.mono fun z hz => hψ' (hOs hz)) hiR
    have hG := normalisedTensor_pairing hpres hwm hwp F ψ (φ : ℝ → ℝ) e₀
      (hSae.mono fun z hz => hψ (hOs hz)) hiF
    simp only [slabVolume_eq_prod] at hR hG
    have heprod : ((e : Space → Space) ∘ Prod.snd)
        =ᵐ[(timeMeasure T).prod (volume : Measure Space)] e₀ ∘ Prod.snd :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp he
    have hER : (fun z : SpaceTime => φ' z.1 * ⟪normalise r z, e₀ z.2⟫)
        =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
          (fun z : SpaceTime => deriv (φ : ℝ → ℝ) z.1 * ⟪normalise r z, e z.2⟫) := by
      filter_upwards [heprod] with z hz
      change e z.2 = e₀ z.2 at hz
      rw [hφ' z.1, hz]
    have hEF : (fun z : SpaceTime => φ z.1 * ⟪normalise F z, e₀ z.2⟫)
        =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
          (fun z : SpaceTime => φ z.1 * ⟪normalise F z, e z.2⟫) :=
      heprod.mono fun z hz => congrArg (fun v : Space => φ z.1 * ⟪normalise F z, v⟫) hz.symm
    refine ⟨hR.1.congr hER, hG.1.congr hEF, ?_⟩
    rw [hR.2, hG.2, integral_congr_ae hER, integral_congr_ae hEF] at hWeak'
    exact hWeak')
  obtain ⟨u, d, hu, hd, hH⟩ := hH1
  exact ⟨⟨WithLp.toLp 2 (u, d), hH⟩, hu, hd⟩

private theorem norm_eq_mass_of_normalised_slice {T : ℝ} (hT : 0 ≤ T)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {f : SpaceTime → Space} (hf : MemLp f 2 (slabMassMeasure T ρ)) (u : TimeL2 T SpatialL2)
    (hu : (u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      l2Slice volume (fun z => Real.sqrt (lagrangianMass X ρ z) • f (flowLift X z))) :
    ‖u‖ = ‖hf.toLp f‖ := by
  obtain ⟨a, ha, hNorm⟩ := sqrtMassVelocity_bochner_energy hT hpres hwm hwp hf
  have hEq : u = a := Lp.ext (hu.trans ha.symm)
  rw [hEq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hNorm, ← real_inner_self_eq_norm_sq (hf.toLp f), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [real_inner_self_eq_norm_sq, hy]

set_option maxHeartbeats 650000 in
/-- The normalised time trace has the two original Eulerian mass norms in its bound. -/
theorem normalisedVelocity_trace_norm_le {T : ℝ} (hT : 0 < T)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {r F : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ))
    (hF : MemLp F 2 (slabMassMeasure T ρ)) (w : H1 (E := SpatialL2) T)
    (hu : ((w : Graph T SpatialL2).fst : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      l2Slice volume (fun z => Real.sqrt (lagrangianMass X ρ z) • r (flowLift X z)))
    (hd : ((w : Graph T SpatialL2).snd : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      l2Slice volume (fun z => Real.sqrt (lagrangianMass X ρ z) • F (flowLift X z))) :
    ‖trace hT w‖ ≤ ‖hr.toLp r‖ / Real.sqrt T + Real.sqrt T * ‖hF.toLp F‖ := by
  have hValue := norm_eq_mass_of_normalised_slice hT.le hpres hwm hwp hr (w : Graph T SpatialL2).fst hu
  have hDerivative := norm_eq_mass_of_normalised_slice hT.le hpres hwm hwp hF
    (w : Graph T SpatialL2).snd hd
  simpa only [hValue, hDerivative] using trace_norm_le hT w

end ChaplyginBlowup.Acoustic
