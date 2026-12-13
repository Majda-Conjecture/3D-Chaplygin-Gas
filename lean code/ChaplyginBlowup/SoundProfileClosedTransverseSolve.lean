import ChaplyginBlowup.SoundProfileTransverseForceTrace
import ChaplyginBlowup.TransverseClosedSupportedAmplitude
import ChaplyginBlowup.TransverseZeroPrescribedClosedTrace
import ChaplyginBlowup.ProfileMaterialRateFromSupportedLabelTrace

/-! The general-layer transverse profile is the physical readout of the
closed history and continuation forced by the actual remainder. -/

noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev Variational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 19000000 in
theorem exists_closedProfileTransverse_of_frameTraces {T C Kf L p : ℝ}
    (hT : 0 < T) (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O K : Set Space} (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (X Y v m : SpaceTime → Space) (R : SoundProfile)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (V H : Space → Trace T (Space →L[ℝ] Space)) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let S₀ := I ×ˢ O
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := O ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ R Ω →
    (∀ (t : I) y, HasDerivWithinAt (fun r => X (r,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ O, m (t,X (t,y)) ≠ 0) →
    (∀ z ∈ S, Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0) →
    (∀ t ∈ I, ∀ y ∉ K, ∀ θ, R ((t,X (t,y)),θ) = 0) →
    ContDiffOn ℝ ∞ Q O → ContDiffOn ℝ ∞ Q₁ O →
    ContDiffOn ℝ ∞ (fun (z : SpaceTime) => traceExtension hT.le (Q z.2) z.1) S₀ →
    ContDiffOn ℝ ∞ (fun (z : SpaceTime) => traceExtension hT.le (Q₁ z.2) z.1) S₀ →
    (∀ y ∈ O, ∀ t : I, V y t = velocityJacobian v (t,X (t,y))) →
    (∀ y ∈ O, ∀ t : I, Q₁ y t = (V y t).comp (Q y t)) →
    (∀ y ∈ O, ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Q y)) (Q₁ y t) I (t:ℝ)) →
    (∀ y ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension hT.le (Q₁ y))
      (-((traceExtension hT.le (H y) t).comp (traceExtension hT.le (Q y) t))) t) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → ‖V y t‖ ≤ L) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → ∀ a, ⟪H y t a,a⟫ ≤ C*‖a‖^2) →
    (∀ y ∈ O, ∀ t : I, ∀ a, ‖a‖ ≤ Kf*‖Q y t a‖) →
    (∀ y ∈ O, ∀ t : I, range (Q y t) = {a : Space | ⟪m (t,X (t,y)),a⟫ = 0}) →
    ∃ (W : Space × ℝ → Trace T E) (κ : SpaceTime × ℝ → Space),
      ContDiffOn ℝ ∞ W D ∧ ContDiffOn ℝ ∞ κ Ω ∧
      (∀ x ∈ D, (0 < (s:ℝ) → totalTimeIntegral s.property.1
        (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧
        ((s:ℝ) = 0 → W x s = 0)) ∧
      (∀ y ∈ O, ∀ (t : I) θ,
        let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
        let z : SpaceTime := (t,X (t,y))
        HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
          ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)-P (phaseTransverse (m z) (R (z,θ)).fst)) I (t:ℝ)) ∧
      (∀ y ∈ O, ∀ (t : I) θ, κ ((t,X (t,y)),θ) = Q y t (W (y,θ) t)) ∧
      (∀ z ∈ S, Periodic (fun θ => κ (z,θ)) p ∧ averageOf p (fun θ => κ (z,θ)) = 0) ∧
      (∀ w ∈ Ω, ⟪m w.1,κ w⟫ = 0) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, κ ((t,X (t,y)),θ) = 0) ∧
      ∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∀ θ, let z : SpaceTime := (t,X (t,y))
        materialDerivative v (fun x => κ (x,θ)) z =
          amplitudeRhs (velocityJacobian v z) (m z) (κ (z,θ))-phaseTransverse (m z) (R (z,θ)).fst := by
  intro I S S₀ Ω D hX hY hm hR hPath hYX hXY hNz hRMean hROff hQ hQ₁ hQj hQ₁j hVel hFrame hD hD₁ hV hH hFiber hRange
  have hDopen : IsOpen D := hO.prod isOpen_univ
  obtain ⟨f,hf,hF,hfRead,hForce⟩ := exists_closedProfileTransverseForceTrace hT X m R hO
    hX hm hR hNz hRMean hROff
  let label (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  have hLabel : ContDiff ℝ ∞ label := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hq : ContDiffOn ℝ ∞ (fun z : ℝ × (Space × ℝ) => traceExtension hT.le (Q z.2.1) z.1) (I ×ˢ D) :=
    hQj.comp hLabel.contDiffOn (fun _ hz => ⟨hz.1,hz.2.1⟩)
  have hq₁ : ContDiffOn ℝ ∞ (fun z : ℝ × (Space × ℝ) => traceExtension hT.le (Q₁ z.2.1) z.1) (I ×ˢ D) :=
    hQ₁j.comp hLabel.contDiffOn (fun _ hz => ⟨hz.1,hz.2.1⟩)
  have hmPull : ContDiffOn ℝ ∞ (fun z : SpaceTime => m (z.1,X z)) S₀ :=
    hm.comp (contDiff_fst.contDiffOn.prodMk (hX.mono (prod_mono Subset.rfl (subset_univ O))))
      (fun _ hz => ⟨hz.1,mem_univ _⟩)
  obtain ⟨μ,_,hμ⟩ := exists_smooth_closedTrace_of_joint hT hO (fun z : SpaceTime => m (z.1,X z)) hmPull
  let Q' (x : Space × ℝ) := Q x.1
  let Q₁' (x : Space × ℝ) := Q₁ x.1
  have hQ' : ContDiffOn ℝ ∞ Q' D := hQ.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hQ₁' : ContDiffOn ℝ ∞ Q₁' D := hQ₁.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  obtain ⟨W,hW,hSolved⟩ := exists_transverse_zeroPrescribedTrace_of_frameTraces s hC hKf hL hGap
    hDopen Q' Q₁' (V ∘ Prod.fst) (H ∘ Prod.fst) f hQ' hQ₁' hf
    (fun x hx t _ => hFrame x.1 hx.1 t) (fun x hx t _ => hD x.1 hx.1 t) (fun x hx => hD₁ x.1 hx.1)
    (fun x hx => hV x.1 hx.1) (fun x hx => hH x.1 hx.1) (fun x hx => hFiber x.1 hx.1)
  obtain ⟨hu,hOff,hLocal⟩ := transverse_closedSupportedAmplitude_of_prescribedTrace hT s hC hKf hL hGap hO
    Q Q₁ V H μ f W hQ hQ₁ hf hW hq hq₁ hF hFrame hD hD₁ hV hH hFiber
    (fun y hy t => by rw [hμ y hy t]; exact hNz t t.property y hy)
    (fun y hy t => by rw [hμ y hy t]; exact hRange y hy t)
    (fun y hy => ⟨(hForce y hy).1,(hForce y hy).2.1,fun t θ => by
      rw [hμ y hy t]
      exact (hForce y hy).2.2.1 t θ,(hForce y hy).2.2.2⟩)
    (fun x hx => (hSolved x hx).1) (fun x hx => (hSolved x hx).2.1) (fun x hx => (hSolved x hx).2.2)
  let u (w : ℝ × (Space × ℝ)) := traceExtension hT.le (traceClmApply T (Q w.2.1) (W w.2)) w.1
  let rate (w : ℝ × (Space × ℝ)) :=
    let t := projIcc 0 T hT.le w.1
    amplitudeRhs (V w.2.1 t) (μ w.2.1 t) (u w)+f w.2 t
  have hRate (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∈ O) (θ : ℝ) :
      HasDerivWithinAt (fun r => u (r,(y,θ))) (rate (t,(y,θ))) I t := by
    simpa only [rate,projIcc_of_mem hT.le ht] using ((hLocal y hy ⟨t,ht⟩).2.2 θ).2
  obtain ⟨hκ,hRead,hκOff,hMaterial⟩ := profile_materialRate_of_supportedLabelTrace hT hO hK hKO X Y v u rate
    hu hY hPath hYX (fun t ht y hy hyK θ => hOff y hy hyK ⟨t,ht⟩ θ) hRate
  let κ (w : SpaceTime × ℝ) : Space := ((univ : Set ℝ) ×ˢ D).indicator u (w.1.1,(Y w.1,w.2))
  have hReadκ (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∈ O) (θ : ℝ) :
      κ ((t,X (t,y)),θ) = u (t,(y,θ)) := hRead t ht y hy θ
  have hOffκ (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∉ K) (θ : ℝ) :
      κ ((t,X (t,y)),θ) = 0 := hκOff t ht y hy θ
  refine ⟨W,κ,hW,hκ,fun x hx => ⟨(hSolved x hx).1,(hSolved x hx).2.1⟩,?_,?_,?_,?_,hOffκ,?_⟩
  · intro y hy t θ
    let P := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
    let z : SpaceTime := (t,X (t,y))
    have hForceAt : f (y,θ) t = -phaseTransverse (m z) (R (z,θ)).fst :=
      hfRead (y,θ) ⟨hy,mem_univ _⟩ t
    have h := (hSolved (y,θ) ⟨hy,mem_univ _⟩).2.2 t
    change HasDerivWithinAt (traceExtension hT.le (W (y,θ)))
      ((-(2:ℝ) • P.comp (Q₁ y t)) (W (y,θ) t)+P (f (y,θ) t)) I (t:ℝ) at h
    rw [hForceAt,map_neg,← sub_eq_add_neg] at h
    exact h
  · intro y hy t θ
    rw [hReadκ t t.property y hy θ]
    simp only [u,traceExtension,projIcc_of_mem hT.le t.property,traceClmApply_apply,Subtype.eta]
  · rintro ⟨t,x⟩ ⟨ht,_⟩
    let y := Y (t,x)
    have hx : X (t,y) = x := hXY ⟨t,ht⟩ x
    by_cases hy : y ∈ K
    · have hEq : (fun θ => κ ((t,x),θ)) = fun θ => u (t,(y,θ)) := by
        funext θ
        rw [← hx]
        exact hReadκ t ht y (hKO hy) θ
      rw [hEq]
      exact ⟨(hLocal y (hKO hy) ⟨t,ht⟩).1,(hLocal y (hKO hy) ⟨t,ht⟩).2.1⟩
    · have hEq : (fun θ => κ ((t,x),θ)) = 0 := by
        funext θ
        rw [← hx]
        exact hOffκ t ht y hy θ
      rw [hEq]
      exact ⟨fun _ => rfl,by simp [averageOf]⟩
  · rintro ⟨⟨t,x⟩,θ⟩ ⟨⟨ht,_⟩,_⟩
    let y := Y (t,x)
    have hx : X (t,y) = x := hXY ⟨t,ht⟩ x
    by_cases hy : y ∈ K
    · rw [← hx,hReadκ t ht y (hKO hy) θ]
      have h := ((hLocal y (hKO hy) ⟨t,ht⟩).2.2 θ).1
      rw [hμ y (hKO hy) ⟨t,ht⟩] at h
      exact h
    · rw [← hx,hOffκ t ht y hy θ,inner_zero_right]
  · intro t ht y hy θ
    let t' : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hMat := hMaterial t ht y (hKO hy) θ
    have hr : rate (t,(y,θ)) =
        amplitudeRhs (velocityJacobian v (t,X (t,y))) (m (t,X (t,y))) (κ ((t,X (t,y)),θ))-
          phaseTransverse (m (t,X (t,y))) (R ((t,X (t,y)),θ)).fst := by
      have htI : t ∈ Icc (0:ℝ) T := t'.property
      have hTime : projIcc 0 T hT.le t = t' := projIcc_of_mem hT.le htI
      change amplitudeRhs (V y (projIcc 0 T hT.le t)) (μ y (projIcc 0 T hT.le t)) (u (t,(y,θ)))+
        f (y,θ) (projIcc 0 T hT.le t) = _
      rw [hTime,hVel y (hKO hy) t',hμ y (hKO hy) t',hfRead (y,θ) ⟨hKO hy,mem_univ _⟩ t',
        ← hReadκ t htI y (hKO hy) θ,sub_eq_add_neg]
    exact hMat.trans hr

end ChaplyginBlowup.Acoustic
