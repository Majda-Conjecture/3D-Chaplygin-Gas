import ChaplyginBlowup.AcousticWeakSourceIdentity
import ChaplyginBlowup.AcousticMassForce

/-! For the canonical variables `(c² p,q)`, the weighted correction is a
local scalar multiplier and a vector multiplier followed by the density
projection. The same weak acoustic solution supplies both parts. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

def weightedSymmetricAcousticFeedback (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) : AcousticFibre →L[ℝ] AcousticFibre :=
  let g := conjugatingLogGradient a R z.2
  let b := ⟪v z,g⟫_ℝ
  let p := WithLp.fstL 2 ℝ ℝ Space
  let q := WithLp.sndL 2 ℝ ℝ Space
  let P := b • p - c z • (innerSL ℝ g).comp q
  let Q := b • q - (velocitySkew v z).comp q - c z • p.smulRight g
  energyPairMap.comp (P.prod Q)

theorem weightedSymmetricAcousticFeedback_apply (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) (p : ℝ) (q : Space) :
    weightedSymmetricAcousticFeedback a R c v z (energyPairMap (c z^2*p,q)) =
      energyPairMap (c z^2*conjugatingScalarSource (c z) p (v z) q
        (conjugatingLogGradient a R z.2),
        weightedPressureOperator a R c v z (p,q)) := by
  let g := conjugatingLogGradient a R z.2
  apply congrArg energyPairMap
  apply Prod.ext
  · change ⟪v z,g⟫_ℝ*(c z^2*p)-c z*⟪g,q⟫_ℝ =
      c z^2*(⟪v z,g⟫_ℝ*p-(c z)⁻¹*⟪g,q⟫_ℝ)
    by_cases hc : c z = 0
    · simp [hc]
    · field_simp [hc] <;> ring
  · change ⟪v z,g⟫_ℝ • q-(velocitySkew v z) q-c z • ((c z^2*p) • g) =
      ⟪v z,g⟫_ℝ • q-(velocitySkew v z) q-c z^3 • (p • g)
    simp only [smul_smul,show c z*(c z^2*p)=c z^3*p by ring]

theorem weightedSymmetricAcousticFeedback_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {a R : ℝ} (hR : 0 < R) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hv : ContDiffOn ℝ ∞ v O) :
    ContDiffOn ℝ ∞ (weightedSymmetricAcousticFeedback a R c v) O := by
  let g (z : SpaceTime) := conjugatingLogGradient a R z.2
  let b (z : SpaceTime) := ⟪v z,g z⟫_ℝ
  let p := WithLp.fstL 2 ℝ ℝ Space
  let q := WithLp.sndL 2 ℝ ℝ Space
  let P (z : SpaceTime) := b z • p-c z • (innerSL ℝ (g z)).comp q
  let Q (z : SpaceTime) := b z • q-(velocitySkew v z).comp q-c z • p.smulRight (g z)
  have hg : ContDiffOn ℝ ∞ g O :=
    ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).contDiffOn
  have hb : ContDiffOn ℝ ∞ b O := hv.inner ℝ hg
  have hi : ContDiffOn ℝ ∞ (fun z => (innerSL ℝ (g z)).comp q) O :=
    ((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hg).clm_comp contDiffOn_const
  have hP : ContDiffOn ℝ ∞ P O := (hb.smul contDiffOn_const).sub (hc.smul hi)
  have hQ : ContDiffOn ℝ ∞ Q O :=
    ((hb.smul contDiffOn_const).sub ((velocitySkew_contDiffOn hO hv).clm_comp contDiffOn_const)).sub
      (hc.smul (contDiffOn_const.smulRight hg))
  let E₁ := energyPairMap.comp (inl ℝ ℝ Space)
  let E₂ := energyPairMap.comp (inr ℝ ℝ Space)
  have he : weightedSymmetricAcousticFeedback a R c v = fun z => (E₁.comp (P z))+(E₂.comp (Q z)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro u
    change energyPairMap (P z u,Q z u) = energyPairMap (P z u,0)+energyPairMap (0,Q z u)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [he]
  exact (contDiffOn_const.clm_comp hP).add (contDiffOn_const.clm_comp hQ)

def massProjectedAcousticForce (a : SmallCoefficient) :
    EnergySpace →L[ℝ] EnergySpace :=
  acousticScalarInsert.comp acousticScalarL2 +
    acousticVectorInsert.comp ((normalizedProjection a).comp acousticVectorL2)

theorem massProjectedAcousticForce_scalar (a : SmallCoefficient) (w : EnergySpace) :
    acousticScalarL2 (massProjectedAcousticForce a w) = acousticScalarL2 w :=
  acousticScalarL2_insert _ _

theorem massProjectedAcousticForce_vector (a : SmallCoefficient) (w : EnergySpace) :
    acousticVectorL2 (massProjectedAcousticForce a w) = normalizedProjection a (acousticVectorL2 w) :=
  acousticVectorL2_insert _ _

theorem massProjectedAcousticForce_continuous :
    Continuous massProjectedAcousticForce :=
  continuous_const.add
    (continuous_const.clm_comp (normalized_continuous.clm_comp continuous_const))

set_option maxHeartbeats 8500000 in
theorem AcousticDriveSolution.weightedSymmetricSources_ae {T a R : ℝ}
    {hT : 0 < T} {c f f' : SpaceTime → ℝ} {v J u F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J) :
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let p := Y.state.p
    let q := Y.state.q
    let P (z : SpaceTime) := weightedPressureBase a R v u F γ z
    let S (z : SpaceTime) := weightedScalarBase a R c f u z
    let L (z : SpaceTime) := weightedSymmetricAcousticFeedback a R c v z
      (energyPairMap (c z^2*p z,q z))
    let A (z : SpaceTime) := vectorFlux (c z) (v z) (q z) (p z)
    let b (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let d (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (p z,q z)
    MemLp b 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p A d →
    IsMassSource (timeMeasure T) (fun t x => (c (t,x))⁻¹)
      (fun z => P z+weightedPressureOperator a R c v z (p z,q z)) Y.source →
    ((fun z => c z^2*Y.source.p z) =ᵐ[slabVolume T] fun z => c z^2*S z+(L z).fst) ∧
    IsMassSource (timeMeasure T) (fun t x => (c (t,x))⁻¹) (fun z => P z+(L z).snd) Y.source := by
  intro γ p q P S L A b d hb hd hEq hPressure
  let O := Ioo 0 T ×ˢ (univ : Set Space)
  letI : IsLocallyFiniteMeasure (slabVolume T) := by
    unfold slabVolume
    infer_instance
  have hb' : LocallyIntegrableOn b O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hb.locallyIntegrable (by norm_num))
  have hd' : LocallyIntegrableOn d O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hd.locallyIntegrable (by norm_num))
  have hSource : b =ᵐ[slabVolume T] d :=
    WeakBalanceOn.source_ae_eq isOpen_Ioo hb' hd' Y.mass_equation hEq
  refine ⟨hSource.mono (fun z hz => ?_),hPressure.congr_raw (Eventually.of_forall fun z => ?_)⟩
  · change Y.source.p z+2*γ z*p z = S z+weightedScalarOperator a R c γ v z (p z,q z) at hz
    rw [weightedScalarOperator_apply] at hz
    have hp : Y.source.p z = S z+conjugatingScalarSource (c z) (p z) (v z) (q z)
        (conjugatingLogGradient a R z.2) := by linarith only [hz]
    change c z^2*Y.source.p z = c z^2*S z+(L z).fst
    rw [show L z = _ from weightedSymmetricAcousticFeedback_apply a R c v z (p z) (q z),hp,mul_add] <;> rfl
  · change P z+weightedPressureOperator a R c v z (p z,q z) = P z+(L z).snd
    rw [show L z = _ from weightedSymmetricAcousticFeedback_apply a R c v z (p z) (q z)] <;> rfl

end ChaplyginBlowup.Acoustic
