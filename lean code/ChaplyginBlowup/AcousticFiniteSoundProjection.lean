import ChaplyginBlowup.AcousticFiniteDensityCoefficients
import ChaplyginBlowup.AcousticFiniteMassProjectionJets
import ChaplyginBlowup.AcousticFiniteRegularisedEnergy
import ChaplyginBlowup.AcousticTimeSubinterval

/-! On every translated subslab the actual density gives the same mass
gradient projection, with one coefficient budget from the original slab. -/

noncomputable section

open Set Finset Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

private theorem exists_soundDensity_coordinateBound
    {T cMin : ℝ} {m : ℕ} (hMin : 0 < cMin)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : List (Fin 3), w.length ≤ m → ∀ (t : Icc (0:ℝ) T) x,
      ‖orderedDerivative (w.map axis) (densityOperator (fun y => (c (t,y))⁻¹)) x‖ ≤ B := by
  classical
  let W := AcousticCoordinateWord m
  let F (t : Icc (0:ℝ) T) := densityOperator (fun y => (c (t,y))⁻¹)
  have hF := soundDensity_continuousBoundedSpatialDerivatives m hMin hc hLower hv G hG hG₀
  have hCap (w : W) : ∃ b : ℝ, 0 ≤ b ∧ ∀ (t : Icc (0:ℝ) T) x,
      ‖orderedDerivative w.directions (F t) x‖ ≤ b := by
    have hw : w.directions.length ≤ m := by
      simpa only [AcousticCoordinateWord.directions,List.length_map,List.length_ofFn] using
        Nat.lt_succ_iff.mp w.1.isLt
    obtain ⟨A,hA,hRep⟩ := hF w.directions hw
    obtain ⟨b,hb⟩ := (isCompact_range hA.norm).bddAbove
    refine ⟨max b 0,le_max_right _ _,fun t x => ?_⟩
    rw [← hRep t x]
    exact ((A t).norm_coe_le_norm x).trans ((hb (mem_range_self t)).trans (le_max_left _ _))
  choose M hM hBound using hCap
  refine ⟨∑ w : W, M w,Finset.sum_nonneg (fun w _ => hM w),?_⟩
  intro w hw t x
  let a : W := AcousticCoordinateWord.ofList w hw
  rw [← AcousticCoordinateWord.directions_ofList w hw]
  exact (hBound a t x).trans (Finset.single_le_sum (fun w _ => hM w) (mem_univ a))

set_option maxHeartbeats 16500000 in
/-- One density budget applies to every actual translated subslab. On
each subslab a single linear projection serves all finite raw sources,
with its exact density commutator through the prescribed order. -/
theorem exists_acousticFinite_soundProjectionOnSubintervals {T cMin cMax : ℝ}
    (hMin : 0 < cMin) (hMax : 0 < cMax) {m : ℕ} (hm : 0 < m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hContinuous : ContinuousOn c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a d : ℝ) (_ha : 0 ≤ a) (hd : 0 < d) (_had : a+d ≤ T),
      let ρ (s : ℝ) (x : Space) := (c (a+(projIcc 0 d hd.le s : ℝ),x))⁻¹
      (∀ s ∈ Icc 0 d, ∀ x, ρ s x = (c (a+s,x))⁻¹) ∧
      ∃ (hρ : ∀ s, MemLp (ρ s) ∞ (volume : Measure Space))
        (hD : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
          orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure d))
        (Q : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2),
        ‖Q‖ ≤ cMax*B ∧ IsTimeMassGradientProjection ρ hρ Q ∧
        HasFiniteMassGradientProjectionControl m cMax⁻¹ hD Q (finiteMassProjectionWordFactor m cMax⁻¹ B) := by
  obtain ⟨B,hB,hCap⟩ := exists_soundDensity_coordinateBound hMin hc hLower hv G hG hG₀
  refine ⟨B,hB,?_⟩
  intro a d ha hd had ρ
  let e := slabTimeEmbedding ha had
  let H (l : List Space) : Trace d EnergySpace := (G l).comp e
  let sh (z : SpaceTime) : SpaceTime := (a+z.1,z.2)
  let c' (z : SpaceTime) := c (sh z)
  let v' (z : SpaceTime) := v (sh z)
  have hsh : Continuous sh := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hcCont : ContinuousOn c' (Icc 0 d ×ˢ (univ : Set Space)) := hContinuous.comp hsh.continuousOn
    (fun z hz => ⟨(e ⟨z.1,hz.1⟩).property,mem_univ z.2⟩)
  have hc' (s : Icc (0:ℝ) d) : ContDiff ℝ ∞ (fun x => c' (s,x)) := hc (e s)
  have hv' (s : Icc (0:ℝ) d) : ContDiff ℝ ∞ (fun x => v' (s,x)) := hv (e s)
  have hH (s : Icc (0:ℝ) d) : HasSpatialWeakDerivativesTo (m-1+3) (fun l => H l s) := by
    rw [show m-1+3 = m+2 by omega]
    exact hG (e s)
  have hH₀ (s : Icc (0:ℝ) d) : (H [] s : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c' (s,x)-1,v' (s,x)) := hG₀ (e s)
  obtain ⟨hVal,hDerivative,hρ,_,hPos,hMem,hMeas,hLip⟩ :=
    soundDensity_finite_spatial_coefficients_on_closedSlab (m-1) hd.le hMin hMax hcCont hc'
      (fun s => hLower (e s)) (fun s => hUpper (e s)) hv' H hH hH₀
  let D (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
  have hD (l : List Space) (hl : l.length ≤ m) : MemLp (D l) ∞ (labelSlabMeasure d) :=
    hMem l (by omega)
  have hDcap (w : List (Fin 3)) (hw : w.length ≤ m) :
      ∀ᵐ z ∂labelSlabMeasure d, ‖D (w.map axis) z‖ ≤ B := by
    have hTime : ∀ᵐ s ∂timeMeasure d, s ∈ Icc 0 d :=
      (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun _ hs => Ioc_subset_Icc_self hs)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hTime] with z hz
    rw [show D (w.map axis) z = orderedDerivative (w.map axis) (densityOperator
      (fun x => (c' (z.1,x))⁻¹)) z.2 from hDerivative (w.map axis) z.1 hz z.2]
    exact hCap w hw (e ⟨z.1,hz⟩) z.2
  obtain ⟨Q,hQ,hProj,hJets⟩ := exists_acousticFinite_timeMassProjection_jets (inv_pos.mpr hMax) hB m ρ hρ
    (Eventually.of_forall fun s => Eventually.of_forall (hPos s)) hD (fun l _ => hMeas l)
      (fun l hl => hLip l (by omega)) hDcap
  exact ⟨hVal,hρ,hD,Q,by simpa only [inv_inv] using hQ,hProj,hJets⟩

end ChaplyginBlowup.Acoustic
