import ChaplyginBlowup.NormalisedSlabEquivalence
import ChaplyginBlowup.PhysicalMassProjection

/-! Weak mass divergence of the reconstructed Eulerian velocity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational ChaplyginBlowup.Helmholtz

/-- All compact smooth spatial tests against the physical mass flux vanish on
almost every time slice. -/
def IsMassSolenoidal {T : ℝ} (ρ : SpaceTime → ℝ) (u : SpaceTime → Space) : Prop :=
  ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest,
    (∫ x, ⟪u (t,x), gradient φ x⟫ ∂massMeasure (fun x : Space => ρ (t,x))) = 0

set_option maxHeartbeats 3200000 in
theorem isMassSolenoidal_of_normalisedProjection {T : ℝ} {X : SpaceTime → Space}
    {ρ : SpaceTime → ℝ}
    (hρm : AEMeasurable ρ (slabVolume T))
    (hρ : ∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x)) ∧ ∀ x, 0 < ρ (t,x))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (W : ℝ → E →L[ℝ] SpatialL2) (P : SlabEndomorphism T)
    (hP : ∀ q : TimeL2 T SpatialL2, (P q : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => gramProjection (W t) (q t))
    (hSlice : ∀ t ∈ Ioo 0 T,
      let μ := massMeasure (fun x : Space => ρ (t,x))
      ∃ L : Fields μ ≃ₗᵢ[ℝ] SpatialL2,
        (∀ (h : Space → Space) (hh : MemLp h 2 μ), ∀ᵐ a ∂(volume : Measure Space),
          L (hh.toLp h) a = Real.sqrt (lagrangianMass X ρ (t,a)) • h (X (t,a))) ∧
        ∀ h : Fields μ, gramProjection (W t) (L h) = L (h - projection μ h))
    {u : SpaceTime → Space} (hu : MemLp u 2 (slabMassMeasure T ρ))
    {q : TimeL2 T SpatialL2}
    (hPull : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      q t a = pullNormalised X ρ u (t,a))
    (hFix : P q = q) : IsMassSolenoidal (T := T) ρ u := by
  unfold IsMassSolenoidal
  have hFix_t := hP q
  rw [hFix] at hFix_t
  filter_upwards [memLp_massSlices hρm hρ hu, hPull, hFix_t, ae_timeInterior T]
    with t htU htQ htP ht
  obtain ⟨L, hL, hProj⟩ := hSlice t ht
  let μ := massMeasure (fun x : Space => ρ (t,x))
  let f := htU.toLp (fun x : Space => u (t,x))
  have hQ : q t = L f := by
    apply Lp.ext
    filter_upwards [htQ, hL _ htU] with a ha hb
    exact ha.trans hb.symm
  have hZero : projection μ f = 0 := by
    have he := htP
    change q t = gramProjection (W t) (q t) at he
    rw [hQ,hProj] at he
    have he' := L.injective he
    exact sub_eq_self.mp he'.symm
  intro φ
  have he := weak_divergence (hρ t ht).1 f φ.contDiff φ.hasCompactSupport
  rw [hZero] at he
  refine (integral_congr_ae ?_).trans he
  filter_upwards [htU.coeFn_toLp, Lp.coeFn_zero (E := Space) (p := 2) (μ := μ)] with x hx h0
  change f x = u (t,x) at hx
  change (0 : Fields μ) x = (0 : Space) at h0
  rw [hx,h0,sub_zero]

end ChaplyginBlowup.Acoustic
