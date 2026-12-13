import ChaplyginBlowup.SpatialFlowMassProjection
import ChaplyginBlowup.PhysicalVelocityFromGraph
import ChaplyginBlowup.WeakGradient

/-! Recovery of the actual physical pressure gradient from the moving complement. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz Variational

theorem ae_timeInterior (T : ℝ) : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
  rw [timeMeasure, ← restrict_Ioo_eq_restrict_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

/-- Square-integrable fields for the physical slab mass have actual mass
(L²) spatial slices at almost every time. -/
theorem memLp_massSlices {T : ℝ} {ρ : SpaceTime → ℝ}
    (hm : AEMeasurable ρ (slabVolume T))
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)) ∧ ∀ x, 0 < ρ (t,x))
    {F : SpaceTime → Space} (hF : MemLp F 2 (slabMassMeasure T ρ)) :
    ∀ᵐ t ∂timeMeasure T, MemLp (fun x : Space => F (t,x)) 2 (massMeasure (fun x => ρ (t,x))) := by
  let G (z : SpaceTime) := Real.sqrt (ρ z) • F z
  have hS : ∀ᵐ z ∂slabVolume T, 0 < ρ z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
      MeasurableSet (Ioo 0 T ×ˢ (univ : Set Space)))] with z hz
    exact (hρ z.1 hz.1).2 z.2
  have hG := (memLp_sqrt_density_energy hm hS hF).1
  rw [slabVolume_eq_prod] at hG
  filter_upwards [l2Slice_ae hG, ae_timeInterior T] with t ht hT
  have hG' : MemLp (fun x : Space => G (t,x)) 2 (volume : Measure Space) :=
    (memLp_congr_ae ht).mp (Lp.memLp (l2Slice volume G t))
  have hInv := memLp_inv_sqrt_density (hρ t hT).1.aemeasurable (Eventually.of_forall (hρ t hT).2) hG'
  refine (memLp_congr_ae ?_).mp hInv
  filter_upwards with x
  change (Real.sqrt (ρ (t,x)))⁻¹ • (Real.sqrt (ρ (t,x)) • F (t,x)) = F (t,x)
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ((hρ t hT).2 x)).ne', one_smul]

set_option maxHeartbeats 4800000 in
/-- The complement of the moving solenoidal projector, converted back to
Eulerian coordinates, is the physical pressure gradient on almost every slice. -/
theorem exists_physical_massGradient {T : ℝ} {X Y : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hY : Measurable Y)
    (hInv : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift Y (flowLift X z) = z)
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    (hρm : AEMeasurable ρ (slabVolume T))
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)) ∧ ∀ x, 0 < ρ (t,x))
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (W : ℝ → U →L[ℝ] SpatialL2) (P : SlabEndomorphism T)
    (hP : ∀ q : TimeL2 T SpatialL2, (P q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => gramProjection (W t) (q t))
    (hSlice : ∀ t ∈ Ioo 0 T,
      let μ := massMeasure (fun x => ρ (t,x))
      ∃ L : Fields μ ≃ₗᵢ[ℝ] SpatialL2,
        (∀ (h : Space → Space) (hh : MemLp h 2 μ), ∀ᵐ a ∂(volume : Measure Space),
          L (hh.toLp h) a = Real.sqrt (lagrangianMass X ρ (t,a)) • h (X (t,a))) ∧
        ∀ h : Fields μ, gramProjection (W t) (L h) = L (h - projection μ h))
    {F : SpaceTime → Space} (hF : MemLp F 2 (slabMassMeasure T ρ)) (G : TimeL2 T SpatialL2)
    (hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      G t a = pullNormalised X ρ F (t,a)) :
    ∃ g : SpaceTime → Space, MemLp g 2 (slabMassMeasure T ρ) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        (G - P G) t a = pullNormalised X ρ g (t,a)) ∧
      (∀ᵐ t ∂timeMeasure T,
        let μ := massMeasure (fun x : Space => ρ (t,x))
        ∃ (hft : MemLp (fun x : Space => F (t,x)) 2 μ)
          (hgt : MemLp (fun x : Space => g (t,x)) 2 μ),
          hgt.toLp (fun x => g (t,x)) = projection μ (hft.toLp (fun x => F (t,x)))) := by
  obtain ⟨g,hg,hgPull,_⟩ := exists_physical_of_bochnerLabel hpres hY hInv hwm hwp (G - P G)
  refine ⟨g,hg,hgPull,?_⟩
  filter_upwards [memLp_massSlices hρm hρ hF, memLp_massSlices hρm hρ hg,
    hG, hgPull, hP G, Lp.coeFn_sub G (P G), ae_timeInterior T] with t hft hgt hFt hGt hPt hSub ht
  let μ := massMeasure (fun x : Space => ρ (t,x))
  obtain ⟨L, hL, hProj⟩ := hSlice t ht
  let f := hft.toLp (fun x => F (t,x))
  let q := hgt.toLp (fun x => g (t,x))
  have h₁ : G t = L f := by
    apply Lp.ext
    filter_upwards [hFt, hL _ hft] with a ha hb
    exact ha.trans hb.symm
  have h₂ : (G - P G) t = L q := by
    apply Lp.ext
    filter_upwards [hGt, hL _ hgt] with a ha hb
    exact ha.trans hb.symm
  refine ⟨hft,hgt,L.injective ?_⟩
  change (G - P G) t = G t - P G t at hSub
  rw [← h₂,hSub,hPt,h₁,hProj, map_sub, sub_sub_cancel]


/-- The recovered pressure gradient has its unique homogeneous Sobolev
potential, and the directional distributional identities hold for the
actual physical field. -/
theorem massGradient_has_potential_slices {T : ℝ} {ρ : SpaceTime → ℝ}
    {F g : SpaceTime → Space} {c : ℝ} (hc : 0 < c)
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)) ∧ ∀ x, c ≤ ρ (t,x))
    (hProj : ∀ᵐ t ∂timeMeasure T,
      let μ := massMeasure (fun x : Space => ρ (t,x))
      ∃ (hft : MemLp (fun x : Space => F (t,x)) 2 μ)
        (hgt : MemLp (fun x : Space => g (t,x)) 2 μ),
        hgt.toLp (fun x => g (t,x)) = projection μ (hft.toLp (fun x => F (t,x)))) :
    ∀ᵐ t ∂timeMeasure T, ∃ (hρt : Continuous (fun x : Space => ρ (t,x)))
      (hgt : MemLp (fun x : Space => g (t,x)) 2 (massMeasure (fun x => ρ (t,x)))),
      let μ := massMeasure (fun x : Space => ρ (t,x))
      let _ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hρt
      ∃ p : Potential,
        (p,hgt.toLp (fun x => g (t,x))) ∈ homogeneousSpace μ ∧
        (∀ q : Potential, (q,hgt.toLp (fun x => g (t,x))) ∈ homogeneousSpace μ → q = p) ∧
        ∀ (φ : ScalarTest) (e : Space),
          (∫ x, p x * fderiv ℝ φ x e) = - ∫ x, ⟪g (t,x),e⟫ * φ x := by
  filter_upwards [hProj,ae_timeInterior T] with t ht hTime
  obtain ⟨hF,hg,he⟩ := ht
  obtain ⟨hct,hlo⟩ := hρ t hTime
  let μ := massMeasure (fun x : Space => ρ (t,x))
  let : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hct
  obtain ⟨k,hk⟩ := volume_le_massMeasure hc hlo
  have hGrad : hg.toLp (fun x : Space => g (t,x)) ∈ gradientSpace μ := he.symm ▸ projection_mem _
  obtain ⟨p,hp,hUnique⟩ := unique_potential μ k hk hGrad
  refine ⟨hct,hg,p,hp,hUnique,?_⟩
  intro φ e
  rw [weak_gradient hk hp φ e]
  congr 1
  apply integral_congr_ae
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul hk).ae_le hg.coeFn_toLp] with x hx
  rw [hx]

end ChaplyginBlowup.Acoustic
