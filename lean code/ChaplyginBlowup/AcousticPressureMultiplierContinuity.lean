import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.AcousticPhysicalFeedbackDecomposition

/-! The actual pressure and prescribed-velocity feedback coefficients
are time continuous as spatial multipliers at the preceding order. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 12000000 in
theorem pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    {T a R : ℝ} (hR : 0 < R) (m : ℕ) {c γ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x)))
    (U : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hU : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => U l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t))
    (hU₀ : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) :
    let I := Icc (0:ℝ) T
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    ((∀ t, ContDiff ℝ ∞ (K t)) ∧ HasContinuousBoundedSpatialDerivativesTo m K) ∧
    ((∀ t, ContDiff ℝ ∞ (Q t)) ∧ HasContinuousBoundedSpatialDerivativesTo m Q) := by
  intro I K Q
  let g := conjugatingLogGradient a R
  have hg : ContDiff ℝ ∞ g := conjugatingLogGradient_contDiff a hR
  obtain ⟨B,hB,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hG : HasContinuousBoundedSpatialDerivativesTo (T := T) m (fun _ => g) :=
    of_timeIndependent g hg (fun l _ => ⟨B l,hB l⟩)
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hF (t : I) : ContDiff ℝ ∞ (F t) := energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hFJ : HasContinuousBoundedSpatialDerivativesTo (m+1) F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) U F hF hU hU₀
  have hVfull : HasContinuousBoundedSpatialDerivativesTo (m+1) (fun (t : I) x => v (t,x)) :=
    hFJ.map (WithLp.sndL 2 ℝ ℝ Space) hF
  have hV' : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => v (t,x)) :=
    fun l hl => hVfull l (by omega)
  have hΓ' : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => γ (t,x)) :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Γ _ hγ hΓ hΓ₀
  let r (t : I) (x : Space) := c (t,x)-1
  have hr (t : I) : ContDiff ℝ ∞ (r t) := (hc t).sub contDiff_const
  have hRfull : HasContinuousBoundedSpatialDerivativesTo (m+1) r := hFJ.map (WithLp.fstL 2 ℝ ℝ Space) hF
  have hR' : HasContinuousBoundedSpatialDerivativesTo m r := fun l hl => hRfull l (by omega)
  have hC' : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)) := by
    simpa only [r,sub_add_cancel] using hR'.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ)) hr
      (fun _ => contDiff_const)
  let A (t : I) (x : Space) := velocityJacobian v (t,x)
  have hA (t : I) : ContDiff ℝ ∞ (A t) := (hv t).fderiv_right (by simp)
  have hAJ : HasContinuousBoundedSpatialDerivativesTo m A := hVfull.fderiv hv
  let Adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  let S := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)-Adj.toContinuousLinearEquiv.toContinuousLinearMap
  have hS (t : I) : ContDiff ℝ ∞ (fun x => velocitySkew v (t,x)) := S.contDiff.comp (hA t)
  have hSJ : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => velocitySkew v (t,x)) := hAJ.map S hA
  let X (t : I) (x : Space) := ⟪v (t,x),g x⟫
  have hX (t : I) : ContDiff ℝ ∞ (X t) := ((innerSL ℝ).contDiff.comp (hv t)).clm_apply hg
  have hXJ : HasContinuousBoundedSpatialDerivativesTo m X := hV'.bilinear (innerSL ℝ) hG hv (fun _ => hg)
  let B₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let B₁ : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  have hC₂ (t : I) : ContDiff ℝ ∞ (fun x => c (t,x)*c (t,x)) := (hc t).mul (hc t)
  have hC₂J : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)*c (t,x)) :=
    hC'.bilinear B₀ hC' hc hc
  let w (t : I) (x : Space) := c (t,x)^3-1
  have hw (t : I) : ContDiff ℝ ∞ (w t) := ((hc t).pow 3).sub contDiff_const
  have hWJ : HasContinuousBoundedSpatialDerivativesTo m w := by
    have hCubeMul : HasContinuousBoundedSpatialDerivativesTo m
        (fun (t : I) x => (c (t,x)*c (t,x))*c (t,x)) := hC₂J.bilinear B₀ hC' hC₂ hc
    have hCube : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)^3) := by
      simpa only [pow_succ _ 2,pow_two] using hCubeMul
    exact hCube.sub (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ)) (fun t => (hc t).pow 3)
      (fun _ => contDiff_const)
  let L := (2:ℝ) • ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
  have hLA (t : I) : ContDiff ℝ ∞ (fun x => L (A t x)) := L.contDiff.comp (hA t)
  have hKG (t : I) : ContDiff ℝ ∞ (fun x => r t x • g x) := (hr t).smul hg
  have hQG (t : I) : ContDiff ℝ ∞ (fun x => w t x • g x) := (hw t).smul hg
  have hKGJ := hR'.bilinear B₁ hG hr (fun _ => hg)
  have hQGJ := hWJ.bilinear B₁ hG hw (fun _ => hg)
  let K' (t : I) (x : Space) := vectorDriftMap (γ (t,x)+X t x)+pressureSkewMap (L (A t x))+
    staticScalarFeedbackMap (r t x • g x)+staticScalarFeedbackMap (g x)
  let Q' (t : I) (x : Space) := vectorDriftMap (X t x)+pressureSkewMap (velocitySkew v (t,x))+
    staticPressureFeedbackMap (w t x • g x)+staticPressureFeedbackMap (g x)
  have hK' (t : I) : ContDiff ℝ ∞ (K' t) :=
    ((((vectorDriftMap.contDiff.comp ((hγ t).add (hX t))).add (pressureSkewMap.contDiff.comp (hLA t))).add
      (staticScalarFeedbackMap.contDiff.comp (hKG t))).add (staticScalarFeedbackMap.contDiff.comp hg))
  have hQ' (t : I) : ContDiff ℝ ∞ (Q' t) :=
    ((((vectorDriftMap.contDiff.comp (hX t)).add (pressureSkewMap.contDiff.comp (hS t))).add
      (staticPressureFeedbackMap.contDiff.comp (hQG t))).add (staticPressureFeedbackMap.contDiff.comp hg))
  have hKJ : HasContinuousBoundedSpatialDerivativesTo m K' := by
    let hD := (hΓ'.add hXJ hγ hX).map vectorDriftMap (fun t => (hγ t).add (hX t))
    let hP := (hAJ.map L hA).map pressureSkewMap hLA
    let hM := hKGJ.map staticScalarFeedbackMap hKG
    let hZ := hG.map staticScalarFeedbackMap (fun _ => hg)
    have hD₀ (t : I) := vectorDriftMap.contDiff.comp ((hγ t).add (hX t))
    have hP₀ (t : I) := pressureSkewMap.contDiff.comp (hLA t)
    have hM₀ (t : I) := staticScalarFeedbackMap.contDiff.comp (hKG t)
    exact (((hD.add hP hD₀ hP₀).add hM (fun t => (hD₀ t).add (hP₀ t)) hM₀).add hZ
      (fun t => ((hD₀ t).add (hP₀ t)).add (hM₀ t)) (fun _ => staticScalarFeedbackMap.contDiff.comp hg))
  have hQJ : HasContinuousBoundedSpatialDerivativesTo m Q' := by
    let hD := hXJ.map vectorDriftMap hX
    let hP := hSJ.map pressureSkewMap hS
    let hM := hQGJ.map staticPressureFeedbackMap hQG
    let hZ := hG.map staticPressureFeedbackMap (fun _ => hg)
    have hD₀ (t : I) := vectorDriftMap.contDiff.comp (hX t)
    have hP₀ (t : I) := pressureSkewMap.contDiff.comp (hS t)
    have hM₀ (t : I) := staticPressureFeedbackMap.contDiff.comp (hQG t)
    exact (((hD.add hP hD₀ hP₀).add hM (fun t => (hD₀ t).add (hP₀ t)) hM₀).add hZ
      (fun t => ((hD₀ t).add (hP₀ t)).add (hM₀ t)) (fun _ => staticPressureFeedbackMap.contDiff.comp hg))
  have hKEq : K = K' := funext fun t => funext fun x =>
    sub_eq_iff_eq_add.mp (velocitySource_perturbation a R c γ v (t,x))
  have hQEq : Q = Q' := funext fun t => funext fun x =>
    sub_eq_iff_eq_add.mp (pressureFeedback_perturbation a R c v (t,x))
  rw [hKEq,hQEq]
  exact ⟨⟨hK',hKJ⟩,⟨hQ',hQJ⟩⟩

end ChaplyginBlowup.Acoustic
