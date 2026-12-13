import ChaplyginBlowup.AcousticProjectedSourceSubinterval

/-! The inverse sound speed is the same mass density on adjacent slabs. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The physical sound density on a translated closed subinterval. -/
abbrev acousticSlabDensity (c : SpaceTime → ℝ) (a d : ℝ) (hd : 0 ≤ d) (s : ℝ) (x : Space) : ℝ :=
  (c (a+(projIcc 0 d hd s : ℝ),x))⁻¹

theorem acousticSlabDensity_ae_onSubinterval {L a b d : ℝ} (hL : 0 ≤ L)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ L) (c : SpaceTime → ℝ) :
    acousticSlabDensity c (a+b) d hd =ᵐ[timeMeasure d] fun s => acousticSlabDensity c a L hL (b+s) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := d))]
    with s hs
  have hs' := Ioc_subset_Icc_self hs
  have ht : b+s ∈ Icc 0 L := ⟨add_nonneg hb hs'.1,(add_le_add (le_refl b) hs'.2).trans hbd⟩
  ext x
  change (c ((a+b)+(projIcc 0 d hd s : ℝ),x))⁻¹ =
    (c (a+(projIcc 0 L hL (b+s) : ℝ),x))⁻¹
  rw [projIcc_of_mem hd hs',projIcc_of_mem hL ht]
  simp only [add_assoc]

theorem acousticSlabDensity_inv_upper_le {T a d cMin cMax : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (had : a+d ≤ T) (hcMin : 0 < cMin) (c : SpaceTime → ℝ)
    (hLower : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hUpper : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≤ cMax) (s : ℝ) (x : Space) :
    cMax⁻¹ ≤ acousticSlabDensity c a d hd s x := by
  let t := slabTimeEmbedding ha had (projIcc 0 d hd s)
  have hPos := hcMin.trans_le (hLower t x)
  exact (inv_le_inv₀ (hPos.trans_le (hUpper t x)) hPos).2 (hUpper t x)

set_option maxHeartbeats 7800000 in
/-- Two projected sources that agree with one joined raw source yield
the actual projection of that raw source on the joined interval. -/
theorem acousticProjectedSource_eq_of_append {a b d κ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 < κ)
    (c : SpaceTime → ℝ)
    {hρₗ : ∀ t, MemLp (acousticSlabDensity c a b hb t) ∞ (volume : Measure Space)}
    {hρᵣ : ∀ t, MemLp (acousticSlabDensity c (a+b) d hd t) ∞ (volume : Measure Space)}
    {hρ : ∀ t, MemLp (acousticSlabDensity c a (b+d) (add_nonneg hb hd) t) ∞ (volume : Measure Space)}
    {Qₗ : TimeL2 b SpatialL2 →L[ℝ] TimeL2 b SpatialL2}
    {Qᵣ : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2}
    {Q : TimeL2 (b+d) SpatialL2 →L[ℝ] TimeL2 (b+d) SpatialL2}
    (hQL : IsTimeMassGradientProjection (acousticSlabDensity c a b hb) hρₗ Qₗ)
    (hQR : IsTimeMassGradientProjection (acousticSlabDensity c (a+b) d hd) hρᵣ Qᵣ)
    (hQ : IsTimeMassGradientProjection (acousticSlabDensity c a (b+d) (add_nonneg hb hd)) hρ Q)
    (hPosL : ∀ t x, κ ≤ acousticSlabDensity c a b hb t x)
    (hPosR : ∀ t x, κ ≤ acousticSlabDensity c (a+b) d hd t x)
    (Gₗ : TimeL2 b EnergySpace) (Gᵣ : TimeL2 d EnergySpace) (G : TimeL2 (b+d) EnergySpace)
    (F : TimeL2 (b+d) EnergySpace)
    (hGL : (G : ℝ → EnergySpace) =ᵐ[timeMeasure b] (Gₗ : ℝ → EnergySpace))
    (hGR : (fun s : ℝ => G (b+s)) =ᵐ[timeMeasure d] (Gᵣ : ℝ → EnergySpace))
    (hFL : (F : ℝ → EnergySpace) =ᵐ[timeMeasure b] (acousticProjectedSource Qₗ Gₗ : ℝ → EnergySpace))
    (hFR : (fun s : ℝ => F (b+s)) =ᵐ[timeMeasure d] (acousticProjectedSource Qᵣ Gᵣ : ℝ → EnergySpace)) :
    F = acousticProjectedSource Q G := by
  have hEndL : 0+b ≤ b+d := by rw [zero_add]; exact le_add_of_nonneg_right hd
  have hWeightL : acousticSlabDensity c a b hb =ᵐ[timeMeasure b]
      fun s => acousticSlabDensity c a (b+d) (add_nonneg hb hd) (0+s) := by
    simpa only [add_zero] using acousticSlabDensity_ae_onSubinterval (a := a) (add_nonneg hb hd) le_rfl hb hEndL c
  have hWeightR := acousticSlabDensity_ae_onSubinterval (a := a) (add_nonneg hb hd) hb hd le_rfl c
  have hGL' : (Gₗ : ℝ → EnergySpace) =ᵐ[timeMeasure b] fun s => G (0+s) := by
    simpa only [zero_add] using hGL.symm
  have hLeft := hQ.acousticProjectedSource_ae_onSubinterval le_rfl hEndL hκ hQL
    (Eventually.of_forall fun t => Eventually.of_forall (hPosL t)) hWeightL G Gₗ hGL'
  have hRight := hQ.acousticProjectedSource_ae_onSubinterval hb le_rfl hκ hQR
    (Eventually.of_forall fun t => Eventually.of_forall (hPosR t)) hWeightR G Gᵣ hGR.symm
  apply Lp.ext
  apply (ae_timeMeasure_append_iff hb hd).mpr
  exact ⟨hFL.trans (by simpa only [zero_add] using hLeft),hFR.trans hRight⟩

end ChaplyginBlowup.Acoustic
