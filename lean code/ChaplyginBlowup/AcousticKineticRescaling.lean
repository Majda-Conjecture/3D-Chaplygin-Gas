import ChaplyginBlowup.AcousticSlabRepresentatives
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! The physical kinetic variables retain the same continuous L² trace
when the symmetric scalar variable is rescaled by c⁻². -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private def scalarFibreProjection : AcousticFibre →L[ℝ] AcousticFibre :=
  (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)

private def vectorFibreProjection : AcousticFibre →L[ℝ] AcousticFibre :=
  (energyPairMap.comp (inr ℝ ℝ Space)).comp (WithLp.sndL 2 ℝ ℝ Space)

private def pressureRescale (a : ℝ) : AcousticFibre →L[ℝ] AcousticFibre :=
  a • scalarFibreProjection + vectorFibreProjection

private theorem pressureRescale_apply (a : ℝ) (U : AcousticFibre) :
    pressureRescale a U = energyPairMap (a*U.fst,U.snd) := by
  simp only [pressureRescale,scalarFibreProjection,vectorFibreProjection,add_apply,comp_apply,
    smul_apply,← map_smul,← map_add]
  apply congrArg energyPairMap
  apply Prod.ext <;> simp [WithLp.fstL,WithLp.sndL,inl,inr,smul_eq_mul]

theorem pressureRescale_kinetic_memLp {μ : Measure SpaceTime} {c : SpaceTime → ℝ}
    {cMin : ℝ} (hMin : 0 < cMin) (hc : AEMeasurable c μ)
    (hLo : ∀ z, cMin ≤ c z) {Y : SpaceTime → AcousticFibre} (hY : MemLp Y 2 μ) :
    MemLp (fun z => energyPairMap (((c z)^2)⁻¹*(Y z).fst,(Y z).snd)) 2 μ := by
  let C := (cMin^2)⁻¹ * ‖scalarFibreProjection‖ + ‖vectorFibreProjection‖
  let P (z : SpaceTime) := pressureRescale ((c z)^2)⁻¹
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hP : AEStronglyMeasurable P μ := by
    have h : AEStronglyMeasurable (fun z => ((c z)^2)⁻¹) μ :=
      (hc.pow_const 2).inv.aestronglyMeasurable
    exact (h.smul aestronglyMeasurable_const).add aestronglyMeasurable_const
  have hBound (z : SpaceTime) : ‖P z‖ ≤ C := by
    have hd : ((c z)^2)⁻¹ ≤ (cMin^2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos (hMin.trans_le (hLo z))) (sq_pos_of_pos hMin)).2
        (pow_le_pow_left₀ hMin.le (hLo z) 2)
    change ‖((c z)^2)⁻¹ • scalarFibreProjection+vectorFibreProjection‖ ≤ C
    refine (norm_add_le (((c z)^2)⁻¹ • scalarFibreProjection) vectorFibreProjection).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hd (norm_nonneg scalarFibreProjection)) _
  have hEval : Continuous (fun x : (AcousticFibre →L[ℝ] AcousticFibre) × AcousticFibre =>
      x.1 x.2) := continuous_fst.clm_apply continuous_snd
  have h := (hY.norm.const_mul C).mono (hEval.comp_aestronglyMeasurable (hP.prodMk hY.1))
    (Eventually.of_forall (fun z => by
      change ‖P z (Y z)‖ ≤ ‖C*‖Y z‖‖
      rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
      exact (P z).le_of_opNorm_le (hBound z) (Y z)))
  simpa only [P,pressureRescale_apply] using h

private theorem inverseSquare_difference {a b L C : ℝ} (hL : 0 < L)
    (ha : L ≤ a) (hb : L ≤ b) (ha' : |a| ≤ C) (hb' : |b| ≤ C) :
    |(a^2)⁻¹-(b^2)⁻¹| ≤ (2*C / L^4) * |a-b| := by
  have ha₀ := hL.trans_le ha
  have hb₀ := hL.trans_le hb
  have he : (a^2)⁻¹-(b^2)⁻¹ = (b-a)*(a+b)/(a^2*b^2) := by
    field_simp [ha₀.ne',hb₀.ne']
    ring
  have hC : 0 ≤ C := (abs_nonneg a).trans ha'
  have hDen : 0 < L^4 := pow_pos hL _
  have hD : L^4 ≤ a^2*b^2 := by
    rw [show L^4 = L^2*L^2 by ring]
    gcongr
  rw [he,abs_div,abs_mul,abs_sub_comm b a,abs_of_pos (mul_pos (sq_pos_of_pos ha₀) (sq_pos_of_pos hb₀))]
  calc
    _ ≤ (|a-b| * (2*C))/(a^2*b^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((abs_add_le a b).trans ((add_le_add ha' hb').trans_eq (by ring))) (abs_nonneg _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ (|a-b| * (2*C))/L^4 := div_le_div_of_nonneg_left (by positivity) hDen hD
    _ = _ := by ring

set_option maxHeartbeats 5700000 in
theorem exists_kineticEnergy_trace {T : ℝ} (hT : 0 ≤ T)
    (U : Trace T EnergySpace) {c : ℝ → Space → ℝ}
    {L C : ℝ} (hL : 0 < L) (hc : ∀ t, Continuous (c t))
    (hMin : ∀ t x, L ≤ c t x) (hMax : ∀ t x, |c t x| ≤ C)
    {Lc : ℝ≥0} (hC : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      |c t x-c s x| ≤ Lc*dist t s) :
    ∃ V : Trace T EnergySpace, ∀ t : Icc (0:ℝ) T,
      (V t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c t x)^2)⁻¹*(U t x).fst,(U t x).snd) := by
  let P (t : ℝ) (x : Space) := pressureRescale ((c t x)^2)⁻¹
  have hP (t : ℝ) : MemLp (P t) ∞ (volume : Measure Space) := by
    have hNZ (x : Space) : (c t x)^2 ≠ 0 := pow_ne_zero _ ((hL.trans_le (hMin t x)).ne')
    have hCont : Continuous (P t) :=
      ((((hc t).pow 2).inv₀ hNZ).smul continuous_const).add continuous_const
    refine memLp_top_of_bound hCont.aestronglyMeasurable
      ((L^2)⁻¹ * ‖scalarFibreProjection‖ + ‖vectorFibreProjection‖) ?_
    filter_upwards with x
    have hB : ((c t x)^2)⁻¹ ≤ (L^2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos (hL.trans_le (hMin t x))) (sq_pos_of_pos hL)).2
        (pow_le_pow_left₀ hL.le (hMin t x) 2)
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hB (norm_nonneg scalarFibreProjection)) ‖vectorFibreProjection‖
  let Q (t : ℝ) := spatialCoefficientL2 (hP t)
  have hC₀ : 0 ≤ C := (abs_nonneg (c 0 0)).trans (hMax 0 0)
  let I : ℝ≥0 := ⟨2*C/L^4,by positivity⟩
  have hQ : LipschitzOnWith (‖scalarFibreProjection‖₊*I*Lc) Q (Icc 0 T) := by
    apply spatialCoefficientL2_lipschitzOn hP
    intro t ht s hs
    filter_upwards with x
    have hDiff :
        P t x-P s x = (((c t x)^2)⁻¹-((c s x)^2)⁻¹) • scalarFibreProjection := by
      change (((c t x)^2)⁻¹ • scalarFibreProjection + vectorFibreProjection) -
        (((c s x)^2)⁻¹ • scalarFibreProjection + vectorFibreProjection) = _
      calc
        _ = ((c t x)^2)⁻¹ • scalarFibreProjection-((c s x)^2)⁻¹ • scalarFibreProjection := by abel
        _ = _ := (sub_smul ((c t x)^2)⁻¹ ((c s x)^2)⁻¹ scalarFibreProjection).symm
    rw [hDiff,norm_smul,Real.norm_eq_abs]
    have h := inverseSquare_difference hL (hMin t x) (hMin s x) (hMax t x) (hMax s x)
    have h₁ : |(c t x^2)⁻¹-(c s x^2)⁻¹| ≤ (I:ℝ) * (Lc * dist t s) :=
      h.trans (mul_le_mul_of_nonneg_left (hC t ht s hs x) I.coe_nonneg)
    exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg scalarFibreProjection)).trans_eq (by push_cast; ring)
  have hCQ : Continuous (fun t : Icc (0:ℝ) T => Q t) :=
    continuousOn_iff_continuous_domRestrict.mp hQ.continuousOn
  let V : Trace T EnergySpace := ⟨fun t => Q t (U t),hCQ.clm_apply U.continuous⟩
  refine ⟨V,fun t => ?_⟩
  filter_upwards [spatialCoefficientL2_ae (hP t) (U t)] with x hx
  exact hx.trans (pressureRescale_apply _ _)

end ChaplyginBlowup.Acoustic
