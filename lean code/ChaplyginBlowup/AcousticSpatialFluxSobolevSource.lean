import ChaplyginBlowup.AcousticCanonicalFluxRemainder
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.ProductL2Slices

/-! The same spatial acoustic flux error provides its actual pressure
divergence and its canonical scalar potential and gradient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

local notation "Fibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 3600000 in
/-- Recognize the scalar component of a spatial flux commutator as the
canonical homogeneous potential of its actual weak spatial derivatives.
The pressure source is the divergence of the vector component of the
same commutator. -/
theorem spatialFluxError_sobolevSource {T : ℝ} (E : TimeL2 T EnergySpace)
    (D : Fin 3 → TimeL2 T EnergySpace)
    (hD : ∀ i, ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative (axis i) (E t) (D i t)) :
    let τ := timeMeasure T
    let S := productL2Slices (E := Fibre) (μ := τ) (ν := (volume : Measure Space))
    let F := S.symm E
    let G (i : Fin 3) := S.symm (D i)
    let U : Variables ℝ :=
      ⟨fun z => ∑ i : Fin 3, (G i z).snd i,
        fun z => WithLp.toLp 2 (fun i : Fin 3 => (G i z).fst),
        fun z => (F z).fst⟩
    U.Sobolev τ := by
  intro τ S F G U
  let p (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let P := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toContinuousLinearMap
  let Q := (ContinuousLinearMap.snd ℝ ℝ Space).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toContinuousLinearMap
  have hP (i : Fin 3) : AEStronglyMeasurable (fun z : SpaceTime => (G i z).snd i) (τ.prod volume) :=
    ((p i).comp Q).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (G i))
  have hQ (i : Fin 3) : AEStronglyMeasurable (fun z : SpaceTime => (G i z).fst) (τ.prod volume) :=
    P.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (G i))
  refine ⟨?_,?_,P.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F),?_⟩
  · change AEStronglyMeasurable (fun z : SpaceTime => ∑ i : Fin 3, (G i z).snd i) (τ.prod volume)
    have hsum : (fun z : SpaceTime => ∑ i : Fin 3, (G i z).snd i) =
        ∑ i : Fin 3, (fun z : SpaceTime => (G i z).snd i) := by
      funext z
      rw [Finset.sum_apply]
    rw [hsum]
    exact Finset.aestronglyMeasurable_sum Finset.univ (fun i _ => hP i)
  · have he (z : SpaceTime) : U.q z = ∑ i : Fin 3, (G i z).fst • axis i := by
      apply PiLp.ext
      intro i
      change (G i z).fst = (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (∑ j : Fin 3, (G j z).fst • axis j)
      rw [map_sum]
      simp [axis,PiLp.single_apply,map_smul,smul_eq_mul,mul_ite]
    rw [show U.q = (fun z => ∑ i : Fin 3, (G i z).fst • axis i) from funext he]
    have hsum : (fun z : SpaceTime => ∑ i : Fin 3, (G i z).fst • axis i) =
        ∑ i : Fin 3, (fun z : SpaceTime => (G i z).fst • axis i) := by
      funext z
      rw [Finset.sum_apply]
    rw [hsum]
    exact Finset.aestronglyMeasurable_sum Finset.univ
      (fun i _ => (hQ i).smul (aestronglyMeasurable_const (b := axis i)))
  · have hF : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, E t x = F (t,x) := by
      have h := productL2Slices_ae F
      change ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S F t x = F (t,x) at h
      rwa [show S F = E from S.apply_symm_apply E] at h
    have hG (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, D i t x = G i (t,x) := by
      have h := productL2Slices_ae (G i)
      change ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, S (G i) t x = G i (t,x) at h
      rwa [show S (G i) = D i from S.apply_symm_apply (D i)] at h
    filter_upwards [hF,ae_all_iff.mpr hG,ae_all_iff.mpr hD] with t ht hGt hDt
    let f := acousticScalarL2 (E t)
    let d (i : Fin 3) := acousticScalarL2 (D i t)
    have hw (i : Fin 3) : IsSpatialWeakDerivative (axis i) f (d i) :=
      (hDt i).compLpL P
    obtain ⟨g,hGrad,hPot⟩ := canonicalPotential_of_spatialWeakDerivatives f d hw
    have hφ : (fun x => U.potential (t,x)) =ᵐ[volume] f := by
      filter_upwards [ht,acousticScalarL2_ae (E t)] with x hx hf
      change f x = (E t x).fst at hf
      rw [hf,hx]
    have hq (i : Fin 3) : ∀ᵐ x ∂volume, d i x = (G i (t,x)).fst := by
      filter_upwards [hGt i,acousticScalarL2_ae (D i t)] with x hx hd
      exact hd.trans (congrArg (fun w : Fibre => w.fst) hx)
    refine ⟨g,?_,EventuallyEq.trans hφ hPot.symm⟩
    filter_upwards [hGrad,ae_all_iff.mpr hq] with x hx hg
    rw [hx]
    apply PiLp.ext
    exact fun i => (hg i).symm

end ChaplyginBlowup.Acoustic
