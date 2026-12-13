import ChaplyginBlowup.SecondPacketPhysicalTransverseTrace
import ChaplyginBlowup.TransverseLabelAngleMeasure
import ChaplyginBlowup.ProfileCylinderRadius
import ChaplyginBlowup.TimeMeanZeroPrimitive
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform low bounds for the actual second packet's leading history.
The label measure, normalized curvature gap and prescribed historical
mean enter the Carleman constants with their original scales. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

/-- The manuscript's weighted label–angle cell is bounded by the unit
cell whenever the support scale is at most one and the radius at least one. -/
theorem weighted_labelAngleMeasure_le_unit {ℓ ρ R : ℝ}
    (hℓ : ℓ ≤ 1) (hρ : 0 ≤ ρ) (hR : 1 ≤ R) :
    (transverseWeightedLabelAngleMeasure ℓ ρ R).real univ ≤
      (transverseWeightedLabelAngleMeasure 1 ρ 1).real univ := by
  let M (r : ℝ) : Measure (Space × ℝ) :=
    volume.withDensity fun z => ENNReal.ofReal (transverseLabelAngleDensity ρ r z)
  have read (l r : ℝ) : transverseWeightedLabelAngleMeasure l ρ r univ =
      M r (transverseLabelAngleRegion l) := by
    rw [transverseWeightedLabelAngleMeasure,comap_subtype_coe_apply
      (measurableSet_transverseLabelAngleRegion l),image_univ,Subtype.range_coe]
  have cell : transverseLabelAngleRegion ℓ ⊆ transverseLabelAngleRegion 1 :=
    Set.prod_mono (Metric.closedBall_subset_closedBall (div_le_div_of_nonneg_right hℓ (by norm_num))) Subset.rfl
  have weight_le : M R ≤ M 1 := withDensity_mono (ae_of_all _ fun p =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (conjugatingWeight_pos ρ R p.1).le
      (conjugatingWeight_antitone_radius hρ zero_lt_one hR p.1) 2))
  have hCompare : transverseWeightedLabelAngleMeasure ℓ ρ R univ ≤
      transverseWeightedLabelAngleMeasure 1 ρ 1 univ := by
    rw [read,read]
    exact (weight_le _).trans (measure_mono cell)
  exact ENNReal.toReal_mono (measure_ne_top _ _) hCompare

/-- The signed historical bound gives a fixed gap and a direct bound
for the reciprocal coercivity constant used in the projected equation. -/
theorem signed_history_coercivity_inverse_le {C s K L : ℝ}
    (hs : 0 ≤ s) (cost : C*s^2 ≤ 1) (hK : 0 < K) (hL : 0 ≤ L) :
    let gap := 1-C*(s/Real.pi)^2
    let κ := gap/(K^2*(1+s/Real.pi*L)^2)
    (1/2:ℝ) ≤ gap ∧ 0 < κ ∧ κ⁻¹ ≤ 2*K^2*(1+s*L)^2 := by
  intro gap κ
  have hπ2 : (2:ℝ) < Real.pi^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have hgap : (1/2:ℝ) ≤ gap := by
    dsimp only [gap]
    rw [div_pow,← mul_div_assoc]
    have h := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).2
      (cost.trans (by linarith only [hπ2] : (1:ℝ) ≤ (1/2)*Real.pi^2))
    linarith only [h]
  have hK₂ : 0 < K^2 := sq_pos_of_pos hK
  have hv : 0 ≤ s/Real.pi*L := by positivity
  have hD : 0 < K^2*(1+s/Real.pi*L)^2 :=
    mul_pos hK₂ (sq_pos_of_pos (by linarith only [hv]))
  have hg : 0 < gap := (by norm_num : (0:ℝ) < 1/2).trans_le hgap
  refine ⟨hgap,div_pos hg hD,?_⟩
  have ht : s/Real.pi ≤ s := div_le_self hs (by linarith only [Real.pi_gt_three])
  have hNum : K^2*(1+s/Real.pi*L)^2 ≤ K^2*(1+s*L)^2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hv])
      (add_le_add_right (mul_le_mul_of_nonneg_right ht hL) 1) 2) hK₂.le
  have hPos : 0 ≤ K^2*(1+s*L)^2 := by positivity
  dsimp only [κ]
  rw [inv_div]
  apply (div_le_iff₀ hg).2
  calc
    _ ≤ K^2*(1+s*L)^2 := hNum
    _ = (2*K^2*(1+s*L)^2)*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

/-- A cap on the very same old amplitude bounds the prescribed mean
coordinate after the exact slow-to-physical time rescaling. -/
theorem CenteredPacketProfileParticles.second_packet_prescribed_mean_bound
    {μ z U R Bflow Cnext seedTime absolute budget CH M : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ) :
    let L := μ*child.target
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    (∀ τ ∈ Icc 0 L, ‖u 0 τ‖ ≤ M) →
    ‖L⁻¹ • ξ‖ ≤ secondPacketLowCoefficientCap μ z Cnext*M := by
  intro L m₀ hL hn ξ u hu old
  let T := child.nextPacketStop
  let P := secondPacketLowCoefficientCap μ z Cnext
  let s : Icc (0:ℝ) T := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
  have hP : 0 < P := by unfold P secondPacketLowCoefficientCap; positivity [inv_pos.mpr hμ]
  have hs : 0 < (s:ℝ) := window.1
  have hM : 0 ≤ M := (norm_nonneg _).trans (old 0 ⟨le_rfl,hL.le⟩)
  obtain ⟨Q,_Q₁,_V,W,_hQ,_hQ₁,_hW,mean,read⟩ := center.physical_transverse_trace hμ window hu
  let Wₛ := restrictTrace s.property.2 (W 0)
  have hBound (t : Icc (0:ℝ) (s:ℝ)) :
      ‖Wₛ t‖ ≤ P*M := by
    let t' : Icc (0:ℝ) T := ⟨t,t.property.1,t.property.2.trans s.property.2⟩
    have ht : μ*(t:ℝ) ∈ Icc (0:ℝ) L :=
      ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    change ‖W 0 t'‖ ≤ P*M
    have lin := (read 0 t').2.2.2.2.1 (W 0 t')
    rw [(read 0 t').2.2.2.2.2.1] at lin
    exact lin.trans (mul_le_mul_of_nonneg_left (old _ ht) hP.le)
  have hSup : ‖Wₛ‖ ≤ P*M := (ContinuousMap.norm_le _ (mul_nonneg hP.le hM)).mpr hBound
  have hMean := norm_totalTimeIntegral_traceToLp_le s.property.1 Wₛ
  rw [mean 0,norm_smul,Real.norm_of_nonneg hs.le] at hMean
  exact le_of_mul_le_mul_left (hMean.trans (mul_le_mul_of_nonneg_left hSup hs.le)) hs

abbrev FirstChildSecondCenterData.second_packet_prescribed_mean_bound
    {μ z U R Bflow Cnext seedTime absolute budget ζ CH M : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ) :=
  @CenteredPacketProfileParticles.second_packet_prescribed_mean_bound μ z U R Bflow Cnext seedTime absolute
    budget CH M child Φ hμ window center.profile_particles

end ChaplyginBlowup.Seed
