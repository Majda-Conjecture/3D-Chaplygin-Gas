import ChaplyginBlowup.SobolevTrajectory
import ChaplyginBlowup.HarmonicScaling
import ChaplyginBlowup.WeakFourierDerivatives

/-! Equations (2.1) and (3.63) use angular frequency. At unit spatial
scale the weighted representative is obtained by dilation of the
Plancherel representative on the same physical L² datum. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform

namespace ChaplyginBlowup.Sobolev

/-- The Jacobian factor for the unnormalized Fourier norm in three dimensions. -/
def angularFourierFactor : ℝ := Real.sqrt ((2*Real.pi)^3)

theorem angularFourierFactor_pos : 0 < angularFourierFactor :=
  Real.sqrt_pos.2 (pow_pos (mul_pos (by norm_num) Real.pi_pos) 3)

private def angularFrequencyScale : ℝ := (2*Real.pi)⁻¹

private theorem angularFrequencyScale_pos : 0 < angularFrequencyScale :=
  inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)

private def angularFrequencyLp (G : SpatialL2) : SpatialL2 :=
  (LocalHarmonic.memLp_dilation G (Lp.memLp G) angularFrequencyScale
    angularFrequencyScale_pos.ne').toLp (fun ξ => G (angularFrequencyScale • ξ))

private theorem coeFn_angularFrequencyLp (G : SpatialL2) :
    ⇑(angularFrequencyLp G) =ᵐ[volume] fun ξ => G (angularFrequencyScale • ξ) :=
  MemLp.coeFn_toLp _

private theorem ae_angularFrequencyScale {P : Space → Prop} (h : ∀ᵐ ξ ∂volume, P ξ) :
    ∀ᵐ ξ ∂volume, P (angularFrequencyScale • ξ) :=
  (Measure.quasiMeasurePreserving_smul volume angularFrequencyScale_pos.ne').ae h

private theorem norm_angularFrequencyLp (G : SpatialL2) :
    ‖angularFrequencyLp G‖ = angularFourierFactor*‖G‖ := by
  have hN : ‖angularFrequencyLp G‖ = lpNorm (fun ξ => G (angularFrequencyScale • ξ)) 2 volume := by
    rw [angularFrequencyLp,Lp.norm_toLp, toReal_eLpNorm]
    exact (LocalHarmonic.memLp_dilation G (Lp.memLp G) angularFrequencyScale
      angularFrequencyScale_pos.ne').aestronglyMeasurable
  have hG : lpNorm G 2 volume = ‖G‖ := by
    rw [← toReal_eLpNorm (Lp.aestronglyMeasurable G),Lp.norm_def]
  have hs : (angularFrequencyScale^3)⁻¹ = (2*Real.pi)^3 := by
    rw [angularFrequencyScale,inv_pow,inv_inv]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg angularFourierFactor_pos.le (norm_nonneg _))).mp
  rw [hN,LocalHarmonic.lpNorm_dilation_sq G (Lp.memLp G) _ angularFrequencyScale_pos,hG,hs,
    mul_pow angularFourierFactor ‖G‖ 2,angularFourierFactor,Real.sq_sqrt (by positivity)]

/-- The actual change to angular frequency on a weighted Plancherel representative. -/
def angularFrequencyChange : SpatialL2 →L[ℝ] SpatialL2 :=
  let L : SpatialL2 →ₗ[ℝ] SpatialL2 :=
    { toFun := angularFrequencyLp
      map_add' := by
        intro G H
        apply Lp.ext
        filter_upwards [coeFn_angularFrequencyLp (G+H),
          ae_angularFrequencyScale (Lp.coeFn_add G H),Lp.coeFn_add (angularFrequencyLp G) (angularFrequencyLp H),
          coeFn_angularFrequencyLp G,coeFn_angularFrequencyLp H] with ξ hGH hadd hsum hG hH
        simpa only [hGH,hsum,hG,hH,Pi.add_apply] using hadd
      map_smul' := by
        intro a G
        apply Lp.ext
        filter_upwards [coeFn_angularFrequencyLp (a • G),
          ae_angularFrequencyScale (Lp.coeFn_smul a G),Lp.coeFn_smul a (angularFrequencyLp G),
          coeFn_angularFrequencyLp G] with ξ ha hsmul hout hG
        simpa only [RingHom.id_apply,ha,hout,hG,Pi.smul_apply] using hsmul }
  L.mkContinuous angularFourierFactor fun G => (norm_angularFrequencyLp G).le

theorem norm_angularFrequencyChange (G : SpatialL2) :
    ‖angularFrequencyChange G‖ = angularFourierFactor*‖G‖ :=
  norm_angularFrequencyLp G

/-- The weighted angular transform at the scale used in (3.63). -/
def IsAngularWeightedTransform (s scale : ℝ) (f G : SpatialL2) : Prop :=
  ⇑G =ᵐ[volume] fun ξ =>
    (1+‖scale⁻¹ • ξ‖^2)^(s/2) • (𝓕 f) (angularFrequencyScale • ξ)

theorem IsWeightedTransform.isAngularWeightedTransform {s : ℝ} {f G : SpatialL2}
    (h : IsWeightedTransform s f G) :
    IsAngularWeightedTransform s 1 f (angularFrequencyChange G) := by
  have hπ : (2*Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  show IsAngularWeightedTransform s 1 f (angularFrequencyLp G)
  unfold IsAngularWeightedTransform
  filter_upwards [coeFn_angularFrequencyLp G,ae_angularFrequencyScale h] with ξ hG hξ
  rw [hG,show G (angularFrequencyScale • ξ) =
    weight s (angularFrequencyScale • ξ) • (𝓕 f) (angularFrequencyScale • ξ) from hξ,
    weight,smul_smul,angularFrequencyScale,mul_inv_cancel₀ hπ,one_smul,inv_one,one_smul]

theorem IsScaledWeightedTransform.isAngularWeightedTransform {s freq : ℝ} {f G : SpatialL2}
    (h : IsScaledWeightedTransform s freq f G) :
    IsAngularWeightedTransform s freq f (angularFrequencyChange G) := by
  have hπ : (2*Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  show IsAngularWeightedTransform s freq f (angularFrequencyLp G)
  unfold IsAngularWeightedTransform
  filter_upwards [coeFn_angularFrequencyLp G,ae_angularFrequencyScale h] with ξ hG hξ
  rw [hG,show G (angularFrequencyScale • ξ) =
    scaledFourierWeight s freq (angularFrequencyScale • ξ) • (𝓕 f) (angularFrequencyScale • ξ) from hξ,
    scaledFourierWeight,smul_smul (2*Real.pi) angularFrequencyScale ξ,angularFrequencyScale,
    mul_inv_cancel₀ hπ,one_smul]

/-- The exact scaled physical norm equals the binomial sum of the original
weak derivatives, including the angular Fourier normalization. -/
theorem exists_angularScaledWeightedTransform_of_weakCoordinateJets {freq : ℝ}
    (hf : 0 < freq) (m : ℕ) (U : List Space → SpatialL2)
    (hU : HasSpatialWeakDerivativesTo m U) :
    ∃ G : SpatialL2, IsAngularWeightedTransform m freq (U []) G ∧
      ‖G‖^2 = angularFourierFactor^2 * ∑ k ∈ Finset.range (m+1),
        (m.choose k:ℝ)*(freq⁻¹^2)^k*∑ I : Fin k → Fin 3,
          ‖U (List.ofFn (fun j => axis (I j)))‖^2 := by
  obtain ⟨G,hG,hNorm⟩ := exists_scaledWeightedTransform_of_weakCoordinateJets hf m U hU
  exact ⟨angularFrequencyChange G,hG.isAngularWeightedTransform,by
    rw [norm_angularFrequencyChange,mul_pow,hNorm]⟩

end ChaplyginBlowup.Sobolev
