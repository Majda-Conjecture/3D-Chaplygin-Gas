import ChaplyginBlowup.AcousticFiniteWeightFeedback
import ChaplyginBlowup.AcousticScalarResidual

/-! Finite spatial coefficient bounds for both scalar source products in
the original weighted mass equation. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 14000000 in
/-- The scalar mass equation uses the actual `c⁻²` conjugation and the
feedback from `c`, `v` and the logarithmic weight. The remaining `2γ`
product uses the mixed Sobolev product rule. -/
theorem weightedScalar_coefficients_of_finite_background
    {T a R cMin : ℝ} (hR : 0 < R) (hMin : 0 < cMin) (m : ℕ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    let I := Icc (0:ℝ) T
    let P (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let Q (t : I) (x : Space) := weightedKineticScalarFeedback a R c 0 v (t,x)
    (∀ t, ContDiff ℝ ∞ (P t)) ∧ HasContinuousBoundedSpatialDerivativesTo m P ∧
      (∀ t, ContDiff ℝ ∞ (Q t)) ∧ HasContinuousBoundedSpatialDerivativesTo m Q := by
  intro I P Q
  let C (t : I) (x : Space) := c (t,x)
  let V (t : I) (x : Space) := v (t,x)
  let L := conjugatingLogGradient a R
  let W (t : I) (x : Space) := energyPairMap (C t x-1,V t x)
  have hW (t : I) : ContDiff ℝ ∞ (W t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hWJ := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := m) le_rfl B W hW hB hB₀
  have hVJ : HasContinuousBoundedSpatialDerivativesTo m V := hWJ.map (WithLp.sndL 2 ℝ ℝ Space) hW
  have hC₁ := hWJ.map (WithLp.fstL 2 ℝ ℝ Space) hW
  change HasContinuousBoundedSpatialDerivativesTo m (fun t x => C t x-1) at hC₁
  have hCJ : HasContinuousBoundedSpatialDerivativesTo m C := by
    simpa only [sub_add_cancel] using hC₁.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  have hN (t : I) (x : Space) : C t x ≠ 0 := (hMin.trans_le (hLo t x)).ne'
  let ρ (t : I) (x : Space) := (C t x)⁻¹
  have hρ (t : I) : ContDiff ℝ ∞ (ρ t) := (hc t).inv (hN t)
  have hρJ : HasContinuousBoundedSpatialDerivativesTo m ρ := hCJ.inv hMin hc hLo
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hP (t : I) : ContDiff ℝ ∞ (P t) :=
    (((hc t).pow 2).inv (fun x => pow_ne_zero 2 (hN t x))).smul contDiff_const
  have hPj : HasContinuousBoundedSpatialDerivativesTo m P := by
    have hC₂ : HasContinuousBoundedSpatialDerivativesTo m (fun t x => (C t x)^2) := by
      have h := hCJ.bilinear (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hCJ hc hc
      change HasContinuousBoundedSpatialDerivativesTo m (fun t x => C t x*C t x) at h
      simpa only [pow_two] using h
    have hLo₂ (t : I) (x : Space) : cMin^2 ≤ (C t x)^2 := pow_le_pow_left₀ hMin.le (hLo t x) 2
    exact (hC₂.inv (sq_pos_of_pos hMin) (fun t => (hc t).pow 2) hLo₂).map A
      (fun t => ((hc t).pow 2).inv (fun x => pow_ne_zero 2 (hN t x)))
  have hL : ContDiff ℝ ∞ L := conjugatingLogGradient_contDiff a hR
  obtain ⟨D,hD,_⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  have hLJ : HasContinuousBoundedSpatialDerivativesTo (T := T) m (fun _ => L) :=
    of_timeIndependent L hL (fun w _ => ⟨D w,hD w⟩)
  let K := (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let J := (ContinuousLinearMap.id ℝ ℝ).smulRight K
  let b (t : I) (x : Space) := ⟪V t x,L x⟫
  let g (t : I) (x : Space) := ρ t x • L x
  have hb (t : I) : ContDiff ℝ ∞ (b t) := ((innerSL ℝ).contDiff.comp (hv t)).clm_apply hL
  have hg (t : I) : ContDiff ℝ ∞ (g t) := (hρ t).smul hL
  have hbJ : HasContinuousBoundedSpatialDerivativesTo m b := hVJ.bilinear (innerSL ℝ) hLJ hv (fun _ => hL)
  have hgJ : HasContinuousBoundedSpatialDerivativesTo m g := hρJ.bilinear (lsmul ℝ ℝ) hLJ hρ (fun _ => hL)
  have hEq : Q = fun t x => J (b t x)+staticScalarFeedbackMap (g t x) := by
    funext t x
    apply ContinuousLinearMap.ext
    intro w
    change energyPairMap (weightedScalarOperator a R c 0 v (t,x) (w.fst,w.snd),0) =
      (b t x) • energyPairMap (w.fst,0)+-energyPairMap (⟪g t x,w.snd⟫,0)
    rw [← map_neg,← map_smul,← map_add]
    apply congrArg energyPairMap
    apply Prod.ext
    · change (⟪v (t,x),L x⟫+2*0)*w.fst-(c (t,x))⁻¹*⟪L x,w.snd⟫ =
        b t x*w.fst+-⟪g t x,w.snd⟫
      simp only [b,V,g,ρ,C,mul_zero,add_zero,real_inner_smul_left,sub_eq_add_neg]
    · simp
  rw [hEq]
  refine ⟨hP,hPj,fun t => (J.contDiff.comp (hb t)).add
    (staticScalarFeedbackMap.contDiff.comp (hg t)),?_⟩
  exact (hbJ.map J hb).add
    (hgJ.map staticScalarFeedbackMap hg) (fun t => J.contDiff.comp (hb t))
    (fun t => staticScalarFeedbackMap.contDiff.comp (hg t))

end ChaplyginBlowup.Acoustic
