import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.ContinuousSpatialProductTrace
import ChaplyginBlowup.AcousticDriveSolution

/-! The preceding symmetric acoustic trace supplies both scalar
fields in the ordinary Bessel source and its actual potential velocity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 13000000 in
theorem AcousticDriveSolution.exists_predecessorSoundPowerTrace
    {T cMin : ℝ} {hT : 0 < T} (hcMin : 0 < cMin)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (n : ℕ) (W : List Space → Trace T EnergySpace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t))
    (hW₀ : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd))
    {s : ℝ} (hs : s = -1 ∨ s = 1) :
    let P : AcousticFibre →L[ℝ] AcousticFibre :=
      (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
    let A (t : Icc (0:ℝ) T) (x : Space) :=
      ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^s-1) • P
    ∃ V : List Space → Trace T EnergySpace,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), V [] t x = A t x (W [] t x)) ∧
      ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = energyPairMap
          ((if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)),
            Y.state.q (t,x)) := by
  intro P A
  let I := Icc (0:ℝ) T
  let c₀ (t : I) (x : Space) := c (t,x)
  have hcs (t : I) : ContDiff ℝ ∞ (c₀ t) := contDiffOn_univ.mp
    (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  have hC (k : ℕ) : HasContinuousBoundedSpatialDerivativesTo k c₀ := by
    let g (t : I) (x : Space) := energyPairMap (c₀ t x-1,v (t,x))
    have hg (t : I) : ContDiff ℝ ∞ (g t) :=
      energyPairMap.contDiff.comp (((hcs t).sub contDiff_const).prodMk (hv t))
    have hJ := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := k) le_rfl G g hg (hG (k+2)) hG₀
    have h := hJ.map (WithLp.fstL 2 ℝ ℝ Space) hg
    change HasContinuousBoundedSpatialDerivativesTo k (fun t x => c₀ t x-1) at h
    simpa only [sub_add_cancel] using h.add
      (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hcs t).sub contDiff_const) (fun _ => contDiff_const)
  let a (t : I) (x : Space) := (c₀ t x)^s
  have hSmooth (t : I) : ContDiff ℝ ∞ (a t) :=
    (hcs t).rpow_const_of_ne (fun x => (hcMin.trans_le (hLo t x)).ne')
  have ha (k : ℕ) : HasContinuousBoundedSpatialDerivativesTo k a := by
    rcases hs with h | h
    · simpa only [a,h,Real.rpow_neg_one] using (hC k).inv hcMin hcs hLo
    · simpa only [a,h,Real.rpow_one] using hC k
  let D := (ContinuousLinearMap.id ℝ ℝ).smulRight P
  have hA (t : I) : ContDiff ℝ ∞ (A t) :=
    contDiff_const.add (((hSmooth t).sub contDiff_const).smul contDiff_const)
  have hContinuity (k : ℕ) : HasContinuousBoundedSpatialDerivativesTo k A := by
    have hShift := (ha k).sub (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      hSmooth (fun _ => contDiff_const)
    exact (HasContinuousBoundedSpatialDerivativesTo.const (ContinuousLinearMap.id ℝ AcousticFibre)).add
      (hShift.map D (fun t => (hSmooth t).sub contDiff_const))
      (fun _ => contDiff_const) (fun t => D.contDiff.comp ((hSmooth t).sub contDiff_const))
  obtain ⟨b,hb,_⟩ := exists_uniformSpatialDerivativeCaps_of_continuousBoundedSpatialDerivatives hT.le hContinuity
  obtain ⟨V,hV,hV₀,_⟩ := exists_trace_spatialJets_of_continuousMultiplier n A hA b hb
    (fun l hl => (hContinuity n).continuous_spatialOrderedMultiplier hA b hb l hl) W hW
  refine ⟨V,hV,hV₀,?_⟩
  intro t
  filter_upwards [hV₀ t,hW₀ t,Y.trace_rep t] with x hVx hWx hYx
  have hState := hYx.trans hWx
  have hP : Y.state.p (t,x) = ((c (t,x))^2)⁻¹*(W [] t x).fst :=
    congrArg (fun z : AcousticFibre => z.fst) hState
  have hQ : Y.state.q (t,x) = (W [] t x).snd :=
    congrArg (fun z : AcousticFibre => z.snd) hState
  have hcne : c (t,x) ≠ 0 := (hcMin.trans_le (hLo t x)).ne'
  have hScalar : (W [] t x).fst = (c (t,x))^2*Y.state.p (t,x) := by
    rw [hP,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hcne),one_mul]
  rw [hVx,hQ]
  change (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^s-1) • P) (W [] t x) = _
  rw [add_apply,id_apply,smul_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (W [] t x).fst+((c (t,x))^s-1)*(W [] t x).fst =
      if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)
    rw [hScalar]
    rcases hs with h | h
    · rw [h,if_pos rfl,Real.rpow_neg_one]
      field_simp [hcne]
      <;> ring
    · rw [h,if_neg (by norm_num : (1:ℝ) ≠ -1),Real.rpow_one]
      ring
  · change (W [] t x).snd+((c (t,x))^s-1) • (0:Space) = (W [] t x).snd
    rw [smul_zero,add_zero]

end ChaplyginBlowup.Acoustic
