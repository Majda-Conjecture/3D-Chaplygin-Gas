import ChaplyginBlowup.RadialEnvelope
import ChaplyginBlowup.SeedAngularMaterialJets
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Integrate the uniform angle slices against Lebesgue measure over one
period. The loss is exactly the square root of its length. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Dyadic

theorem periodCylinder_l2_of_spatial_slices {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : Space × ℝ → E} (hF : Continuous F) {p A : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (slice : ∀ θ ∈ Ioc (0:ℝ) p, MemLp (fun x => F (x,θ)) 2 volume ∧
      lpNorm (fun x => F (x,θ)) 2 volume ≤ A) :
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
    MemLp F 2 ν ∧ lpNorm F 2 ν ≤ Real.sqrt p*A := by
  intro ν
  let σ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) p)
  have hσ : σ univ = ENNReal.ofReal p := by simp [σ,Real.volume_Ioc]
  have hsq : (eLpNorm F 2 ν)^2 ≤ (ENNReal.ofReal (Real.sqrt p*A))^2 := by
    rw [l2_square_integral]
    calc
      _ = ∫⁻ θ, ∫⁻ x, ‖F (x,θ)‖ₑ^2 ∂(volume : Measure Space) ∂σ :=
        lintegral_prod_symm _ (hF.measurable.enorm.pow_const (2:ℕ)).aemeasurable
      _ ≤ ∫⁻ _θ, (ENNReal.ofReal A)^2 ∂σ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := p))] with θ hθ
        rw [← l2_square_integral,← ofReal_lpNorm (slice θ hθ).1]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (slice θ hθ).2) _
      _ = _ := by rw [lintegral_const,hσ,ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_pow,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg p) 2,Real.sq_sqrt hp,mul_comm]
  have h := (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp hsq
  have hm : MemLp F 2 ν := ⟨hF.aestronglyMeasurable,h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm,?_⟩
  rw [← ofReal_lpNorm hm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) hA)).mp h

theorem continuous_mixed_coordinate_angle_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {V : SpaceTime × ℝ → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ V Ω → ∀ t ∈ I, ∀ j : ℕ, ∀ l : List (Fin 3),
      Continuous (fun z : Space × ℝ => orderedDerivative (l.map axis) (fun x =>
        orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) V ((t,x),z.2)) z.1) := by
  intro I S Ω hV t ht j l
  let A (z : SpaceTime) := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ))
    V ((t,z.2),z.1)
  have hΩ : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have hA : ContDiff ℝ ∞ A := contDiffOn_univ.mp
    ((orderedDerivativeWithin_contDiffOn hΩ hV _).comp
      ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst).contDiffOn
      (fun z _ => ⟨⟨ht,mem_univ z.2⟩,mem_univ z.1⟩))
  let P := (univ : Set ℝ) ×ˢ (univ : Set Space)
  let W := (l.map axis).map (fun e => ((0,e):SpaceTime))
  have hU : UniqueDiffOn ℝ P := uniqueDiffOn_univ.prod uniqueDiffOn_univ
  have he (z : Space × ℝ) : orderedDerivative (l.map axis) (fun x => A (z.2,x)) z.1 =
      orderedDerivativeWithin P W A (z.2,z.1) :=
    (orderedDerivativeWithin_spaceSlice uniqueDiffOn_univ hA.contDiffOn (mem_univ z.2) (l.map axis) z.1).symm
  have hD : Continuous (orderedDerivativeWithin P W A) := continuousOn_univ.mp (by
    simpa only [P,univ_prod_univ] using (orderedDerivativeWithin_contDiffOn hU hA.contDiffOn W).continuousOn)
  exact (hD.comp (continuous_snd.prodMk continuous_fst)).congr (fun z => (he z).symm)

end ChaplyginBlowup.Seed
