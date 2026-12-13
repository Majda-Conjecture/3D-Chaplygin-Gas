import ChaplyginBlowup.AcousticConjugatingSources
import ChaplyginBlowup.AcousticOrderedEquations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Compute the vector and scalar sources after conjugation by the spatial weight and take ordered derivatives.
The acoustic state determines the terms of the same order. Commutators with the coefficients enter the remainder. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def velocityJacobian (v : SpaceTime → Space) (z : SpaceTime) : Space →L[ℝ] Space :=
  fderiv ℝ (fun x => v (z.1,x)) z.2

def velocitySkew (v : SpaceTime → Space) (z : SpaceTime) : Space →L[ℝ] Space :=
  velocityJacobian v z - (velocityJacobian v z).adjoint

theorem velocitySkew_norm (v : SpaceTime → Space) (z : SpaceTime) :
    ‖velocitySkew v z‖ ≤ 2 * ‖velocityJacobian v z‖ := by
  apply (norm_sub_le _ _).trans_eq
  rw [(ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map, two_mul]

theorem velocityJacobian_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v O) :
    ContDiffOn ℝ ∞ (velocityJacobian v) O := by
  have h : ContDiffOn ℝ ∞ (fun z =>
      (fderiv ℝ v z).comp (inr ℝ ℝ Space)) O :=
    (hv.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const
  apply h.congr
  rintro ⟨t,x⟩ hz
  exact (((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv

theorem velocitySkew_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ ∞ v O) :
    ContDiffOn ℝ ∞ (velocitySkew v) O := by
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have h := velocityJacobian_contDiffOn hO hv
  exact h.sub (adj.toContinuousLinearEquiv.contDiff.comp_contDiffOn h)

abbrev conjugatingLogGradient (a R : ℝ) (x : Space) : Space :=
  gradient (fun y => Real.log (conjugatingWeight a R y)) x

theorem conjugatingWeight_contDiff (a R : ℝ) : ContDiff ℝ ∞ (conjugatingWeight a R) :=
  (contDiff_const.add ((contDiff_id.norm_sq ℝ).div_const (R^2))).rpow_const_of_ne
    (fun _ => by positivity)

theorem conjugatingLogGradient_contDiff (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (conjugatingLogGradient a R) := by
  rw [show conjugatingLogGradient a R = fun x => (a/(R^2+‖x‖^2)) • x from
    funext fun x => conjugatingWeight_log_gradient a hR x]
  have hd (x : Space) : R^2 + ‖x‖^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos hR 2) (sq_nonneg _)).ne'
  exact (contDiff_const.div (contDiff_const.add (contDiff_id.norm_sq ℝ)) hd).smul contDiff_id

def weightedPressureBase (a R : ℝ) (v u F : SpaceTime → Space) (γ : SpaceTime → ℝ) (z : SpaceTime) : Space :=
  let g := conjugatingLogGradient a R z.2
  conjugatingWeight a R z.2 • F z -
    ((2:ℝ) • velocityJacobian v z - (γ z + ⟪v z,g⟫) • ContinuousLinearMap.id ℝ Space) (u z)

def weightedScalarBase (a R : ℝ) (c f : SpaceTime → ℝ) (u : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  (c z)⁻¹^2 * conjugatingWeight a R z.2 * f z -
    (c z)⁻¹ * ⟪conjugatingLogGradient a R z.2,u z⟫

def weightedPressureOperator (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) : (ℝ × Space) →L[ℝ] Space :=
  let g := conjugatingLogGradient a R z.2
  ⟪v z,g⟫ • snd ℝ ℝ Space - (velocitySkew v z).comp (snd ℝ ℝ Space) -
    (c z)^3 • (fst ℝ ℝ Space).smulRight g

def weightedScalarOperator (a R : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) : (ℝ × Space) →L[ℝ] ℝ :=
  let g := conjugatingLogGradient a R z.2
  (⟪v z,g⟫+2*γ z) • fst ℝ ℝ Space - (c z)⁻¹ • (innerSL ℝ g).comp (snd ℝ ℝ Space)

theorem weightedPressureOperator_apply (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) (p : ℝ) (q : Space) :
    weightedPressureOperator a R c v z (p,q) =
      -(velocitySkew v z) q + conjugatingPressureSource (c z) p (v z) q (conjugatingLogGradient a R z.2) := by
  unfold weightedPressureOperator conjugatingPressureSource
  simp only [sub_apply, smul_apply, comp_apply, coe_snd', coe_fst', smulRight_apply, smul_smul]
  abel

theorem weightedScalarOperator_apply (a R : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) (p : ℝ) (q : Space) :
    weightedScalarOperator a R c γ v z (p,q) =
      2 * γ z * p + conjugatingScalarSource (c z) p (v z) q (conjugatingLogGradient a R z.2) := by
  unfold weightedScalarOperator conjugatingScalarSource
  simp only [sub_apply, smul_apply, comp_apply, coe_snd', coe_fst', innerSL_apply_apply, smul_eq_mul]
  ring

private theorem ordered_linear_forcing_split {O : Set SpaceTime} (hO : IsOpen O)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ds : List SpaceTime) {a : SpaceTime → E →L[ℝ] F} {U : SpaceTime → E}
    {G : SpaceTime → F} (ha : ContDiffOn ℝ ∞ a O) (hU : ContDiffOn ℝ ∞ U O)
    (hG : ContDiffOn ℝ ∞ G O) :
    EqOn (orderedDerivative ds (fun z => G z + a z (U z))) (fun z =>
      a z (orderedDerivative ds U z) + (orderedDerivative ds G z + orderedCommutator ds a U z)) O := by
  intro z hz
  rw [orderedDerivative_add hO ds hG (ha.clm_apply hU) hz]
  unfold orderedCommutator
  abel

set_option maxHeartbeats 1900000 in
/-- The raw projected forcing and the scalar forcing of the conjugated
system, after differentiating in the actual ordered spatial directions. -/
theorem ordered_weighted_acoustic_forces {O : Set SpaceTime} (hO : IsOpen O)
    (a : ℝ) {R : ℝ} (hR : 0 < R) (ds : List SpaceTime)
    {c p ψ β γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hc₀ : ∀ z ∈ O, c z ≠ 0) (hv : ContDiffOn ℝ ∞ v O)
    (hp : ContDiffOn ℝ ∞ p O) (hψ : ContDiffOn ℝ ∞ ψ O) (hγ : ContDiffOn ℝ ∞ γ O)
    (hf : ContDiffOn ℝ ∞ f O) (hu : ContDiffOn ℝ ∞ u O) (hF : ContDiffOn ℝ ∞ F O) :
    let U := fun z => (p z, spatialGradient ψ z)
    let pI := orderedDerivative ds p
    let qI := spatialGradient (orderedDerivative ds ψ)
    let ρ := fun z => (c z)⁻¹
    let H₀ := weightedPressureBase a R v u F γ
    let G₀ := weightedScalarBase a R c f u
    let H := fun z => H₀ z + weightedPressureOperator a R c v z (U z)
    let G := fun z => G₀ z + weightedScalarOperator a R c γ v z (U z)
    let dρ := fun z => (ρ z)⁻¹ • orderedCommutator ds (fun w => ρ w • ContinuousLinearMap.id ℝ Space)
      (fun w => H w - spatialGradient β w) z
    ContDiffOn ℝ ∞ H O ∧ ContDiffOn ℝ ∞ G O ∧
    EqOn (fun z => orderedDerivative ds H z + dρ z) (fun z =>
      -(velocitySkew v z) (qI z) + conjugatingPressureSource (c z) (pI z) (v z) (qI z)
        (conjugatingLogGradient a R z.2) +
      (orderedDerivative ds H₀ z + orderedCommutator ds (weightedPressureOperator a R c v) U z + dρ z)) O ∧
    EqOn (orderedDerivative ds G) (fun z =>
      2*γ z*pI z + conjugatingScalarSource (c z) (pI z) (v z) (qI z)
        (conjugatingLogGradient a R z.2) +
      (orderedDerivative ds G₀ z + orderedCommutator ds (weightedScalarOperator a R c γ v) U z)) O := by
  intro U pI qI ρ H₀ G₀ H G dρ
  let g (z : SpaceTime) := conjugatingLogGradient a R z.2
  let w (z : SpaceTime) := conjugatingWeight a R z.2
  have hg : ContDiffOn ℝ ∞ g O :=
    ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).contDiffOn
  have hw : ContDiffOn ℝ ∞ w O := ((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn
  have hvg : ContDiffOn ℝ ∞ (fun z => ⟪v z,g z⟫) O := hv.inner ℝ hg
  have hA := velocityJacobian_contDiffOn hO hv
  have hΩ := velocitySkew_contDiffOn hO hv
  have hρ := hc.inv hc₀
  have Hbase : ContDiffOn ℝ ∞ H₀ O := (hw.smul hF).sub
    (((contDiffOn_const (c := (2:ℝ))).smul hA |>.sub ((hγ.add hvg).smul contDiffOn_const)).clm_apply hu)
  have Gbase : ContDiffOn ℝ ∞ G₀ O :=
    (((hρ.pow 2).mul hw).mul hf).sub (hρ.mul (hg.inner ℝ hu))
  have Hop : ContDiffOn ℝ ∞ (weightedPressureOperator a R c v) O :=
    ((hvg.smul contDiffOn_const).sub (hΩ.clm_comp contDiffOn_const)).sub
      ((hc.pow 3).smul (contDiffOn_const.smulRight hg))
  have hI : ContDiffOn ℝ ∞ (fun z => (innerSL ℝ (g z)).comp (snd ℝ ℝ Space)) O :=
    ((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hg).clm_comp contDiffOn_const
  have Gop : ContDiffOn ℝ ∞ (weightedScalarOperator a R c γ v) O :=
    ((hvg.add (contDiffOn_const.mul hγ)).smul contDiffOn_const).sub (hρ.smul hI)
  have hq := spatialGradient_contDiffOn hO hψ
  have hU : ContDiffOn ℝ ∞ U O := hp.prodMk hq
  have hUa : EqOn (orderedDerivative ds U) (fun z => (pI z,qI z)) O := by
    intro z hz
    rw [orderedDerivative_prod hO ds hp hq hz]
    change (_,orderedDerivative ds (spatialGradient ψ) z) = (_,qI z)
    rw [orderedDerivative_spatialGradient hO ds hψ hz]
  refine ⟨Hbase.add (Hop.clm_apply hU),Gbase.add (Gop.clm_apply hU),?_,?_⟩
  · intro z hz
    change orderedDerivative ds (fun x => H₀ x + weightedPressureOperator a R c v x (U x)) z + dρ z = _
    rw [ordered_linear_forcing_split hO ds Hop hU Hbase hz]
    dsimp only
    rw [hUa hz,weightedPressureOperator_apply]
    abel
  · intro z hz
    change orderedDerivative ds (fun x => G₀ x + weightedScalarOperator a R c γ v x (U x)) z = _
    rw [ordered_linear_forcing_split hO ds Gop hU Gbase hz]
    dsimp only
    rw [hUa hz,weightedScalarOperator_apply]

end ChaplyginBlowup.Acoustic
