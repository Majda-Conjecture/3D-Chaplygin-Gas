import ChaplyginBlowup.LagrangianChangeOfVariables
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! A change of variables along the background flow gives the mass-weighted integration by parts formula for smooth fields. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem lagrangianMass_continuousOn_of_contDiffTwo {O U : Set SpaceTime} (hO : IsOpen O)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} (hX : ContDiffOn ℝ 2 X O)
    (hρ : ContinuousOn ρ U) (hmap : MapsTo (flowLift X) O U) :
    ContinuousOn (lagrangianMass X ρ) O := by
  have hLift : ContinuousOn (flowLift X) O := continuous_fst.continuousOn.prodMk hX.continuousOn
  have hDet := ContinuousLinearMap.continuous_det.comp_continuousOn
    (jacobian_contDiffOn_one_of_two hO hX).continuousOn
  apply ((hρ.comp hLift hmap).mul hDet).congr
  intro z hz
  have hXd := (hX.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have hslice : DifferentiableAt ℝ (fun b => X (z.1, b)) z.2 :=
    hXd.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  unfold lagrangianMass
  rw [Piola.jacobian_eq_matrix hslice, LinearMap.det_toMatrix]
  rfl

theorem lagrangianMass_continuousOn {O U : Set SpaceTime} (hO : IsOpen O)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O)
    (hρ : ContinuousOn ρ U) (hmap : MapsTo (flowLift X) O U) :
    ContinuousOn (lagrangianMass X ρ) O :=
  lagrangianMass_continuousOn_of_contDiffTwo hO
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hρ hmap

/-- The Eulerian mass integral after pullback by the actual flow. -/
theorem integral_mass_pullback {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hw : ∀ᵐ z ∂slabVolume T, 0 ≤ lagrangianMass X ρ z)
    {f : SpaceTime → ℝ} (hf : AEStronglyMeasurable f (slabMassMeasure T ρ)) :
    (∫ y, f y ∂slabMassMeasure T ρ) =
      ∫ z, lagrangianMass X ρ z * f (flowLift X z) ∂slabVolume T := by
  let w (z : SpaceTime) := (lagrangianMass X ρ z).toNNReal
  have hwm' : AEMeasurable w (slabVolume T) := measurable_real_toNNReal.comp_aemeasurable hwm
  have hf' : AEStronglyMeasurable f
      (Measure.map (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))) := hpres.map_eq.symm ▸ hf
  have hfInt := MeasureTheory.integral_map hpres.measurable.aemeasurable hf'
  rw [hpres.map_eq] at hfInt
  rw [hfInt]
  change (∫ z, f (flowLift X z) ∂(slabVolume T).withDensity (fun z => w z)) = _
  rw [integral_withDensity_eq_integral_smul₀ hwm']
  apply integral_congr_ae
  filter_upwards [hw] with z hz
  simp [w, NNReal.smul_def, Real.coe_toNNReal _ hz, smul_eq_mul]

section Smooth

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
  {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O)
  (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
  (hmap : MapsTo (flowLift X) O U)
  (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
  (hMass : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z) * ρ z) U)

include hO hU hX hv hρ hmap hflow hMass in
theorem lagrangianMassPairing_hasDerivAt {f g : SpaceTime → Space}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    let y := flowLift X (t, a)
    HasDerivAt (fun s => lagrangianMass X ρ (s, a) *
        ⟪f (flowLift X (s, a)), g (flowLift X (s, a))⟫)
      (lagrangianMass X ρ (t, a) *
        (⟪materialDerivative v f y, g y⟫ + ⟪f y, materialDerivative v g y + γ y • g y⟫)) t := by
  intro y
  have hfg := HasDerivAt.inner ℝ (hasDerivAt_flowLift hO hU hX hmap hflow hf ht)
    (hasDerivAt_flowLift hO hU hX hmap hflow hg ht)
  have hw := lagrangianMass_hasDerivAt hO hU hX hv hρ hmap hflow hMass ht
  let w := lagrangianMass X ρ (t, a)
  have he :
      w * (⟪materialDerivative v f y, g y⟫ + ⟪f y, materialDerivative v g y + γ y • g y⟫) =
        (γ y * w) * ⟪f y, g y⟫ +
          w * (⟪f y, materialDerivative v g y⟫ + ⟪materialDerivative v f y, g y⟫) := by
    rw [inner_add_right, real_inner_smul_right]
    ring
  rw [show lagrangianMass X ρ (t, a) = w from rfl, he]
  exact hw.mul hfg

include hO hU hX hv hρ hmap hflow hMass in
/-- On the actual density-weighted slab, smooth Eulerian fields satisfy
`D* = -D - γ` against a test field vanishing at both ends. -/
theorem materialDerivative_mass_adjoint {T : ℝ} (hT : 0 ≤ T)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hw : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), 0 ≤ lagrangianMass X ρ z)
    {f g : SpaceTime → Space} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hends : ∀ a : Space, g (flowLift X (0, a)) = 0 ∧ g (flowLift X (T, a)) = 0)
    (hDf : Integrable (fun y => ⟪materialDerivative v f y, g y⟫) (slabMassMeasure T ρ))
    (hDg : Integrable (fun y => ⟪f y, materialDerivative v g y + γ y • g y⟫)
      (slabMassMeasure T ρ)) :
    (∫ y, ⟪materialDerivative v f y, g y⟫ ∂slabMassMeasure T ρ) =
      -(∫ y, ⟪f y, materialDerivative v g y + γ y • g y⟫ ∂slabMassMeasure T ρ) := by
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  let pair (y : SpaceTime) :=
    ⟪materialDerivative v f y, g y⟫ + ⟪f y, materialDerivative v g y + γ y • g y⟫
  let weighted (z : SpaceTime) := lagrangianMass X ρ z * pair (flowLift X z)
  let w (z : SpaceTime) := (lagrangianMass X ρ z).toNNReal
  have hI : Integrable pair (slabMassMeasure T ρ) := hDf.add hDg
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hS : S ⊆ O := fun _ hz => hSlab ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hmassMeas : AEMeasurable (lagrangianMass X ρ) (slabVolume T) :=
    ((lagrangianMass_continuousOn hO hX hρ.continuousOn hmap).mono hS).aemeasurable hSm
  have hwm : AEMeasurable w (slabVolume T) :=
    measurable_real_toNNReal.comp_aemeasurable hmassMeas
  have hwAe : ∀ᵐ z ∂slabVolume T, 0 ≤ lagrangianMass X ρ z :=
    (ae_restrict_mem hSm).mono hw
  have heq : (fun z => w z • pair (flowLift X z)) =ᵐ[slabVolume T] weighted := by
    filter_upwards [ae_restrict_mem hSm] with z hz
    simp [weighted, w, NNReal.smul_def, Real.coe_toNNReal _ (hw z hz), smul_eq_mul]
  have hiComp : Integrable (pair ∘ flowLift X) ((slabVolume T).withDensity (fun z => w z)) :=
    hpres.integrable_comp_of_integrable hI
  have hiW : Integrable weighted (slabVolume T) :=
    ((integrable_withDensity_iff_integrable_smul₀ hwm).mp hiComp).congr heq
  have hIntegral := integral_mass_pullback hpres hmassMeas hwAe hI.aestronglyMeasurable
  have hZero : (∫ y, pair y ∂slabMassMeasure T ρ) = 0 := by
    rw [slabVolume_eq_prod] at hiW hIntegral
    rw [hIntegral, integral_prod_symm weighted hiW]
    have hAe : (fun a => ∫ t, weighted (t, a) ∂TimeSobolev.timeMeasure T) =ᵐ[volume]
        (fun _ : Space => (0 : ℝ)) := by
      filter_upwards [hiW.prod_left_ae] with a ha
      have hi : IntervalIntegrable (fun t => weighted (t, a)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ha
      have hd (t : ℝ) (ht : t ∈ uIcc 0 T) :
          HasDerivAt (fun s => lagrangianMass X ρ (s, a) *
            ⟪f (flowLift X (s, a)), g (flowLift X (s, a))⟫) (weighted (t, a)) t :=
        lagrangianMassPairing_hasDerivAt hO hU hX hv hρ hmap hflow hMass hf hg
          (hSlab ⟨(uIcc_of_le hT) ▸ ht, mem_univ a⟩)
      change (∫ t in Ioc 0 T, weighted (t, a)) = 0
      rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      simp [(hends a).1, (hends a).2]
    rw [integral_congr_ae hAe, integral_zero]
  change (∫ y, ⟪materialDerivative v f y, g y⟫ + ⟪f y, materialDerivative v g y + γ y • g y⟫
    ∂slabMassMeasure T ρ) = 0 at hZero
  rw [integral_add hDf hDg] at hZero
  linarith only [hZero]

end Smooth

end ChaplyginBlowup.Acoustic
