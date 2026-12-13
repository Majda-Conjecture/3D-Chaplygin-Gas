import ChaplyginBlowup.ManuscriptFourierNorm

/-! Recover the ordinary weighted transform from the original angular-frequency datum. -/
noncomputable section
open Filter MeasureTheory
open scoped FourierTransform
namespace ChaplyginBlowup.Sobolev

private abbrev angularFrequencyScale : ℝ := (2*Real.pi)⁻¹

private theorem frequencyChange_ae (G : SpatialL2) :
    (angularFrequencyChange G : Space → ℂ) =ᵐ[volume] fun ξ => G (angularFrequencyScale • ξ) :=
  MemLp.coeFn_toLp (LocalHarmonic.memLp_dilation G (Lp.memLp G) angularFrequencyScale
    (inv_ne_zero (mul_pos (by norm_num) Real.pi_pos).ne'))

private theorem ae_angularFrequencyScale {P : Space → Prop} (h : ∀ᵐ ξ ∂volume, P ξ) :
    ∀ᵐ ξ ∂volume, P (angularFrequencyScale • ξ) :=
  (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (mul_pos (by norm_num) Real.pi_pos).ne')).ae h

private theorem angularFrequencyChange_bijective : Function.Bijective angularFrequencyChange := by
  constructor
  · intro G H hGH
    have hz : angularFrequencyChange (G-H) = 0 := by rw [map_sub,hGH,sub_self]
    have h := norm_angularFrequencyChange (G-H)
    rw [hz,norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp
      ((mul_eq_zero.mp h.symm).resolve_left angularFourierFactor_pos.ne'))
  · intro H
    let a := 2*Real.pi
    have ha : 0 < a := mul_pos (by norm_num) Real.pi_pos
    have hm := LocalHarmonic.memLp_dilation H (Lp.memLp H) a ha.ne'
    let G := hm.toLp (fun ξ => H (a • ξ))
    have hG : (G : Space → ℂ) =ᵐ[volume] fun ξ => H (a • ξ) := MemLp.coeFn_toLp _
    refine ⟨G,Lp.ext ?_⟩
    filter_upwards [frequencyChange_ae G,ae_angularFrequencyScale hG] with ξ hd he
    calc
      angularFrequencyChange G ξ = G (angularFrequencyScale • ξ) := hd
      _ = H (a • (angularFrequencyScale • ξ)) := he
      _ = _ := by rw [smul_smul,show a*angularFrequencyScale = 1 from mul_inv_cancel₀ ha.ne',one_smul]

/-- Convert in either direction between the physical angular-frequency
representative and the Plancherel representative on the same datum. -/
def angularFrequencyEquiv : SpatialL2 ≃L[ℝ] SpatialL2 :=
  ContinuousLinearEquiv.ofBijective angularFrequencyChange
    (LinearMap.ker_eq_bot.mpr angularFrequencyChange_bijective.1)
    (LinearMap.range_eq_top.mpr angularFrequencyChange_bijective.2)

/-- Membership with the manuscript's unit-scale angular weight supplies
the normalized Fourier representative of that same physical field. -/
theorem IsAngularWeightedTransform.isWeightedTransform {s : ℝ} {f H : SpatialL2}
    (h : IsAngularWeightedTransform s 1 f H) :
    IsWeightedTransform s f (angularFrequencyEquiv.symm H) := by
  let G := angularFrequencyEquiv.symm H
  have ha : (2*Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have he : angularFrequencyChange G = H := angularFrequencyEquiv.apply_symm_apply H
  have hRep : (H : Space → ℂ) =ᵐ[volume] fun ξ => G (angularFrequencyScale • ξ) := by
    rw [← he]
    exact frequencyChange_ae G
  have ht := hRep.symm.trans h
  have hq := (Measure.quasiMeasurePreserving_smul volume ha).ae ht
  filter_upwards [hq] with ξ hξ
  change G ξ = weight s ξ • (𝓕 f) ξ
  change G ((2*Real.pi : ℝ)⁻¹ • ((2*Real.pi : ℝ) • ξ)) =
    (1+‖(1:ℝ)⁻¹ • ((2*Real.pi : ℝ) • ξ)‖^2)^(s/2) •
      (𝓕 f) ((2*Real.pi : ℝ)⁻¹ • ((2*Real.pi : ℝ) • ξ)) at hξ
  simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul,inv_one,one_mul,weight] using hξ

end ChaplyginBlowup.Sobolev
