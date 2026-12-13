import ChaplyginBlowup.GramTransport
import ChaplyginBlowup.SlabOperatorCalculus
import ChaplyginBlowup.TimeOperatorProduct

/-! A weak projected momentum yields a genuine mass-normalised velocity time graph. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup.Variational

open TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Inverting the Gram family preserves operator-norm continuity at every
invertible time. -/
theorem gramInverse_continuousOn {I : Set ℝ} (U : ℝ → E →L[ℝ] F)
    (hU : ContinuousOn U I) (hG : ∀ t ∈ I, IsUnit (gramOperator (U t))) :
    ContinuousOn (fun t => Ring.inverse (gramOperator (U t))) I := by
  have hUa : ContinuousOn (fun t => (U t).adjoint) I :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hU
  have hGram : ContinuousOn (fun t => gramOperator (U t)) I := hUa.clm_comp hU
  intro t ht
  obtain ⟨e, he⟩ := hG t ht
  have hI : ContinuousAt Ring.inverse (gramOperator (U t)) :=
    he ▸ (hasFDerivAt_ringInverse (𝕜 := ℝ) e).continuousAt
  exact ContinuousAt.comp_continuousWithinAt (f := fun s => gramOperator (U s)) hI (hGram t ht)

/-- The orthogonal projection onto the actual moving image is continuous in
operator norm on the time interval. -/
theorem gramProjection_continuousOn {I : Set ℝ} (U : ℝ → E →L[ℝ] F)
    (hU : ContinuousOn U I) (hG : ∀ t ∈ I, IsUnit (gramOperator (U t))) :
    ContinuousOn (fun t => gramProjection (U t)) I :=
  hU.clm_comp ((gramInverse_continuousOn U hU hG).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hU))

/-- A time-dependent Gram inverse recovers the actual (H¹) velocity from
a momentum on the fixed Hilbert domain. -/
theorem exists_gramVelocity_timeGraph {T : ℝ} (hT : 0 < T) (U D : ℝ → E →L[ℝ] F)
    (hU : ContinuousOn U (Icc 0 T)) (hD : ContinuousOn D (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt U (D t) t)
    (hG : ∀ t ∈ Icc 0 T, IsUnit (gramOperator (U t))) (p : H1 (E := E) T) :
    let G' (t : ℝ) := (D t).adjoint.comp (U t) + (U t).adjoint.comp (D t)
    let R (t : ℝ) := Ring.inverse (gramOperator (U t))
    let J' (t : ℝ) := (D t).comp (R t) - (U t).comp (R t * G' t * R t)
    ∃ w : H1 (E := F) T,
      (∀ᵐ t ∂timeMeasure T, (w : Graph T F).fst t = gramVelocityMap (U t) ((p : Graph T E).fst t)) ∧
      ∀ᵐ t ∂timeMeasure T,
        (w : Graph T F).snd t = J' t ((p : Graph T E).fst t) + gramVelocityMap (U t) ((p : Graph T E).snd t) := by
  intro G' R J'
  let J (t : ℝ) := gramVelocityMap (U t)
  have hUa : ContinuousOn (fun t => (U t).adjoint) (Icc 0 T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hU
  have hDa : ContinuousOn (fun t => (D t).adjoint) (Icc 0 T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hD
  have hR : ContinuousOn R (Icc 0 T) := gramInverse_continuousOn U hU hG
  have hG' : ContinuousOn G' (Icc 0 T) := (hDa.clm_comp hU).add (hUa.clm_comp hD)
  have hJ : ContinuousOn J (Icc 0 T) := hU.clm_comp hR
  have hJ' : ContinuousOn J' (Icc 0 T) :=
    (hD.clm_comp hR).sub (hU.clm_comp ((hR.mul hG').mul hR))
  have hDJ (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt J (J' t) t :=
    gramVelocityMap_hasDerivAt (hd t ht) (hG t (Ioo_subset_Icc_self ht))
  obtain ⟨M, hM⟩ := exists_timeOperator_action J hJ
  obtain ⟨N, hN⟩ := exists_timeOperator_action J' hJ'
  let w := timeOperatorProductGraph M N (p : Graph T E)
  have hw : w ∈ H1 (E := F) T := timeOperatorProductGraph_mem_H1 hT J J' hJ hJ' hDJ M N hM hN p.property
  refine ⟨⟨w, hw⟩, hM (p : Graph T E).fst, ?_⟩
  change ∀ᵐ t ∂timeMeasure T, (N (p : Graph T E).fst + M (p : Graph T E).snd) t = _
  filter_upwards [Lp.coeFn_add (N (p : Graph T E).fst) (M (p : Graph T E).snd),
    hN (p : Graph T E).fst, hM (p : Graph T E).snd] with t ht hn hm
  change (N (p : Graph T E).fst + M (p : Graph T E).snd) t = _ at ht
  exact ht.trans (congrArg₂ (· + ·) hn hm)

end ChaplyginBlowup.Variational
