import ChaplyginBlowup.AcousticRadialFeedback
import ChaplyginBlowup.AcousticKineticNorm
import ChaplyginBlowup.LagrangianChangeOfVariables
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The output force is an actual element of time-space L² in the
physical mass measure, with the radial feedback norm from Lebesgue L². -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Dyadic

theorem slabMassMeasure_le_smul_volume {T C : ℝ} {ρ : SpaceTime → ℝ}
    (hUpper : ∀ᵐ z ∂slabVolume T, ρ z ≤ C) :
    slabMassMeasure T ρ ≤ ENNReal.ofReal C • slabVolume T := by
  rw [slabMassMeasure]
  conv_rhs => rw [← withDensity_one (μ := slabVolume T),← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [hUpper] with z hz
  simpa only [Function.comp_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using ENNReal.ofReal_le_ofReal hz

theorem slabMassLp_of_memLp {T C : ℝ} {ρ : SpaceTime → ℝ} {F : SpaceTime → Space}
    (hUpper : ∀ᵐ z ∂slabVolume T, ρ z ≤ C)
    (hF : MemLp F 2 ((timeMeasure T).prod (volume : Measure Space))) :
    ∃ G : MassSlabL2 T ρ, (G : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] F ∧
      ‖G‖ₑ ≤ (ENNReal.ofReal C)^(1/2:ℝ)*eLpNorm F 2 ((timeMeasure T).prod volume) := by
  have hF' : MemLp F 2 (slabVolume T) := by rwa [slabVolume_eq_prod]
  have hMeasure := slabMassMeasure_le_smul_volume hUpper
  have hG : MemLp F 2 (slabMassMeasure T ρ) :=
    (hF'.smul_measure ENNReal.ofReal_ne_top).mono_measure hMeasure
  refine ⟨hG.toLp F,hG.coeFn_toLp,?_⟩
  rw [Lp.enorm_toLp hG]
  apply (eLpNorm_mono_measure F hMeasure).trans_eq
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num),slabVolume_eq_prod]
  norm_num [smul_eq_mul]

theorem acoustic_skewSource_memLp {μ : Measure SpaceTime} (U : Variables ℝ)
    (hU : MemLp U.kineticPair 2 μ)
    {Ω : SpaceTime → Space →L[ℝ] Space} (hΩ : MemLp Ω ⊤ μ) :
    MemLp (fun z => -(Ω z (U.q z))) 2 μ := by
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hQ : MemLp U.q 2 μ := by
    have h := Q.lipschitz.comp_memLp Q.map_zero hU
    change MemLp (Q ∘ U.kineticPair) 2 μ at h
    exact h
  have hEval : Continuous (fun e : (Space →L[ℝ] Space) × Space => e.1 e.2) :=
    continuous_fst.clm_apply continuous_snd
  have hM : AEStronglyMeasurable (fun z => Ω z (U.q z)) μ :=
    hEval.comp_aestronglyMeasurable (hΩ.1.prodMk hQ.1)
  apply MemLp.neg
  exact MemLp.of_bilin (p := ⊤) (q := 2) (r := 2) (fun A y => A y) 1 hΩ hQ
    hM (Eventually.of_forall fun z => by
      rw [one_mul]
      exact (Ω z).le_opNNNorm (U.q z))

theorem exists_massAcousticFeedback {T C : ℝ} {ρ : SpaceTime → ℝ}
    (hUpper : ∀ᵐ z ∂slabVolume T, ρ z ≤ C)
    (U : Variables ℝ) (hU : MemLp U.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)))
    {Ω : SpaceTime → Space →L[ℝ] Space} (hΩ : MemLp Ω ⊤ ((timeMeasure T).prod (volume : Measure Space)))
    {B : ℝ → ℝ} (hB : ∀ r ∈ Ioi 0, 0 ≤ B r) (hMono : AntitoneOn B (Ioi 0))
    (hCoeff : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), 0 < ‖z.2‖ → ‖Ω z‖ ≤ B ‖z.2‖) :
    ∃ G : MassSlabL2 T ρ, (G : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] (fun z => -(Ω z (U.q z))) ∧
      ‖G‖ₑ ≤ (ENNReal.ofReal C)^(1/2:ℝ)*(2:ℝ≥0∞)^((2:ℝ)⁻¹) *
        eLpNorm B 2 (volume.restrict (Ioi 0)) * localEnergy (timeMeasure T) U.size := by
  let τ := timeMeasure T
  obtain ⟨G,hG,hN⟩ := slabMassLp_of_memLp hUpper (acoustic_skewSource_memLp U hU hΩ)
  have h : ∀ᵐ z ∂τ.prod (volume : Measure Space), 0 < ‖z.2‖ →
      ‖Ω z‖ ≤ B ‖z.2‖ ∧ |(0:ℝ)| ≤ B ‖z.2‖ :=
    hCoeff.mono fun z hz hpos => ⟨hz hpos,by simpa only [abs_zero] using hB _ hpos⟩
  refine ⟨G,hG,hN.trans ?_⟩
  exact (mul_le_mul_right (acoustic_radial_feedback_costs τ U hB hMono (γ := 0) h).2.2 _).trans_eq
    (by ac_rfl)

end ChaplyginBlowup.Acoustic
