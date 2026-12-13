import ChaplyginBlowup.AcousticFiniteExogenousJets
import ChaplyginBlowup.AcousticFiniteVelocitySourceFormula
import ChaplyginBlowup.SmoothBackgroundSobolevTrace

/-! The actual weighted force at fixed order uses only a finite family of
bounded coefficient derivatives and the recovered velocity of the drive. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
/-- Construct the forcing at any fixed order, including the first four
orders of the base induction. The coefficient words have (m+3) background
derivatives of `v` available and (m+2) derivatives of `γ`. -/
theorem exists_weightedAcousticExogenous_fixedSpatialJets
    {T a R : ℝ} (hT : 0 < T) (hR : 0 < R) (m : ℕ)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x)))
    (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (U []) t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo m J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    ∃ E : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo m E ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x)) := by
  let I := Icc (0:ℝ) T
  let W (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let L := pressureSkewMap.comp ((2:ℝ) • ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))
  let D (t : I) (x : Space) := fderiv ℝ (fun y => v (t,y)) x
  let G₀ (t : I) (x : Space) := vectorDriftMap (γ (t,x))
  let G₁ (t : I) (x : Space) := L (D t x)
  let K (t : I) (x : Space) := acousticWeightFeedback a R c v (t,x)
  have hBg (t : I) : ContDiff ℝ ∞ (W t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hW := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G W hBg hG hG₀
  have hV : HasContinuousBoundedSpatialDerivativesTo (m+1) (fun (t : I) x => v (t,x)) :=
    hW.map (WithLp.sndL 2 ℝ ℝ Space) hBg
  have hDrift : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => γ (t,x)) :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl Γ _ hγ hΓ hΓ₀
  have hD (t : I) : ContDiff ℝ ∞ (D t) := (hv t).fderiv_right (by simp)
  have h₀ (t : I) : ContDiff ℝ ∞ (G₀ t) := vectorDriftMap.contDiff.comp (hγ t)
  have h₁ (t : I) : ContDiff ℝ ∞ (G₁ t) := L.contDiff.comp (hD t)
  have h₀J : HasContinuousBoundedSpatialDerivativesTo m G₀ := hDrift.map vectorDriftMap hγ
  have h₁J : HasContinuousBoundedSpatialDerivativesTo m G₁ := (hV.fderiv hv).map L hD
  obtain ⟨hK,hKJ⟩ := acousticWeightFeedback_continuousBoundedSpatialDerivatives (a := a)
    hR m hc hv G (fun t l j hl => hG t l j (hl.trans_le (Nat.le_succ _))) hG₀
  let P := (energyPairMap.comp (inr ℝ ℝ Space)).comp (WithLp.sndL 2 ℝ ℝ Space)
  let Q := (compL ℝ AcousticFibre AcousticFibre AcousticFibre).flip P
  have hEq : (fun (t : I) (x : Space) => weightedVelocityAcousticSource a R c γ v (t,x)) =
      fun t x => Q (K t x+(G₀ t x+G₁ t x)) := by
    funext t x
    ext1 y
    change weightedVelocityAcousticSource a R c γ v (t,x) (energyPairMap (0,y.snd)) =
      (K t x+(G₀ t x+G₁ t x)) (energyPairMap (0,y.snd))
    simpa only [_root_.add_apply,add_assoc,K,G₀,G₁,L,D,comp_apply,smul_apply,id_apply,velocityJacobian] using
      weightedVelocityAcousticSource_eq_weight_add_gamma_sub_jacobian a R c γ v (t,x) y.snd
  have hSmooth (t : I) : ContDiff ℝ ∞ (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) := by
    rw [congrFun hEq t]
    exact Q.contDiff.comp ((hK t).add ((h₀ t).add (h₁ t)))
  have hJets : HasContinuousBoundedSpatialDerivativesTo m
      (fun (t : I) x => weightedVelocityAcousticSource a R c γ v (t,x)) := by
    rw [hEq]
    exact (hKJ.add (h₀J.add h₁J h₀ h₁) hK (fun t => (h₀ t).add (h₁ t))).map Q
      (fun t => (hK t).add ((h₀ t).add (h₁ t)))
  let U₀ (l : List Space) := traceToLp hT.le (U l)
  have hU₀sp : HasTimeL2SpatialWeakDerivativesTo m U₀ := by
    intro l d hl
    filter_upwards [traceToLp_ae hT.le (U l),traceToLp_ae hT.le (U (d::l))] with t hi hj
    change U₀ l t = U l (projIcc 0 T hT.le t) at hi
    change U₀ (d::l) t = U (d::l) (projIcc 0 T hT.le t) at hj
    rw [hi,hj]
    exact hU _ l d hl
  exact exists_weightedAcousticExogenous_finite_jets hT m (fun t ht => hC ⟨t,ht⟩)
    U₀ hU₀sp hU₀ J hJ hJ₀ hSmooth hJets

end ChaplyginBlowup.Acoustic
