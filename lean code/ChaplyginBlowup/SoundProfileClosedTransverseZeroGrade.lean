import ChaplyginBlowup.SoundProfileUnprojectedForceTrace
import ChaplyginBlowup.TransverseCarlemanForPrescribedTrace

/-! The manuscript's zero time grade on the actual transverse solution.
The prescribed history, physical forcing, and transverse readout all
refer to the same Gram trajectory. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

private theorem applyAmplitudeInverse {X F : Type} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν₂ ν₀ : Measure X}
    {α K : ℝ} (hα : 0 < α) {u : X → F}
    (h₂ : MemLp u 2 ν₂) (h₀ : MemLp u ∞ ν₀)
    (hK : lpNorm u 2 ν₂+lpNorm u ∞ ν₀ ≤ α*K) :
    MemLp (α⁻¹ • u) 2 ν₂ ∧ MemLp (α⁻¹ • u) ∞ ν₀ ∧
      lpNorm (α⁻¹ • u) 2 ν₂+lpNorm (α⁻¹ • u) ∞ ν₀ ≤ K := by
  refine ⟨h₂.const_smul _,h₀.const_smul _,?_⟩
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr hα.le),← mul_add]
  exact (mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr hα.le)).trans_eq
    (by rw [← mul_assoc,inv_mul_cancel₀ hα.ne',one_mul])

set_option maxHeartbeats 8000000 in
theorem closedProfile_transverseZeroGrade_of_actualForce
    {T p α C Kf L Qmax Q₁max J : ℝ} (hT : 0 < T) (hα : 0 < α)
    (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (hQmax : 0 ≤ Qmax) (hQ₁max : 0 ≤ Q₁max) (hJ : 0 ≤ J)
    {A r rf CQ CQ₁ H₂ H₀ : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hrf : 0 ≤ rf)
    (hCQ : 0 ≤ CQ) (hCQ₁ : 0 ≤ CQ₁) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀)
    (g : Trace T ℝ) (hg : ∀ t, 0 < g t) (hgHistory : ∀ t : Icc (0:ℝ) T, t ≤ s → g t = 1)
    {ℓ w Rw : ℝ} (hℓ : 0 < ℓ) {O : Set Space} (hO : IsOpen O)
    (hCover : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
    (X v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ)
    (G R : SoundProfile) (κ : SpaceTime × ℝ → Space)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (V H : Space → Trace T (Space →L[ℝ] Space))
    (W : Space × ℝ → Trace T E) :
    let I := Icc (0:ℝ) T
    let O' := O ×ˢ (univ : Set ℝ)
    let S := I ×ˢ O'
    let d := transverseLabelAngleAxis
    let P (x : Space) (t : I) := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
    let B (x : Space) (t : I) := -(2:ℝ) • (P x t).comp (Q₁ x t)
    let pull (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,X (z.1,z.2.1)),z.2.2)
    let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G (pull z)
    let ν₂ := transverseWeightedLabelAngleMeasure ℓ w Rw
    let ν₀ := transverseLabelAngleMeasure ℓ
    ContDiffOn ℝ ∞ Q O → ContDiffOn ℝ ∞ Q₁ O → ContDiffOn ℝ ∞ F S →
    (∀ y ∈ O, ∀ t : I, t ≤ s → Q₁ y t = (V y t).comp (Q y t)) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → HasDerivWithinAt (traceExtension hT.le (Q y)) (Q₁ y t) I (t:ℝ)) →
    (∀ y ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension hT.le (Q₁ y))
      (-((traceExtension hT.le (H y) t).comp (traceExtension hT.le (Q y) t))) t) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → ‖V y t‖ ≤ L) →
    (∀ y ∈ O, ∀ t : I, t ≤ s → ∀ u, ⟪H y t u,u⟫ ≤ C*‖u‖^2) →
    (∀ y ∈ O, ∀ t : I, ∀ u, ‖u‖ ≤ Kf*‖Q y t u‖) →
    (∀ y ∈ O, ∀ t : I, range (Q y t) = {u : Space | ⟪b (t,X (t,y)),u⟫ = 0}) →
    EqOn (fun z => -phaseTransverse (b (pull z).1) (R (pull z)).fst)
      (fun z => -phaseTransverse (b (pull z).1) (F z)) S →
    (∀ y ∈ O, ∀ (t : I) β,
      let z : SpaceTime := (t,X (t,y))
      HasDerivWithinAt (traceExtension hT.le (W (y,β)))
        (B y t (W (y,β) t)-P y t (phaseTransverse (b z) (R (z,β)).fst)) I (t:ℝ)) →
    (∀ x ∈ O', (0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) →
    (∀ x ∈ O', ∀ t : I, κ ((t,X (t,x.1)),x.2) = Q x.1 t (W x t)) →
    (∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ‖Q y‖ ≤ Qmax ∧ ‖Q₁ y‖ ≤ Q₁max) →
    (∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B' : Trace T (E →L[ℝ] E)) (U : Evolution T hT.le B'),
      (∀ t, B' t = B y t) → ∀ l t : I, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J*g t/g l) →
    (∀ (t : I) (x : transverseLabelAngleRegion ℓ) m,
      ‖orderedWordJet d (fun y => Q y.1 t) x.val m‖ ≤ CQ*weight m A r ∧
      ‖orderedWordJet d (fun y => Q₁ y.1 t) x.val m‖ ≤ CQ₁*weight m A r) →
    (∀ m (t : I), let U (x : transverseLabelAngleRegion ℓ) :=
      profileSlabTimeWordJet d (α*g t)⁻¹ F 0 t m x.val;
      MemLp U 2 ν₂ ∧ lpNorm U 2 ν₂ ≤ H₂*weight m A rf ∧
      MemLp U ∞ ν₀ ∧ lpNorm U ∞ ν₀ ≤ H₀*weight m A rf) →
    let coercivity := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
    let Amax := 2*Kf*Q₁max
    let K := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Qmax^2/coercivity))
    let D₀ := 1+K*(Real.sqrt s*Amax)
    let K₀ := (1+J)*max (max 1 D₀) (2*(K*Real.sqrt s+(T-(s:ℝ))))
    let CP := 6*Kf^2*CQ
    let radius := 2*max (max (16*r*(1+3*Kf^2*CQ^2)) rf) 0*(1+K₀*(6*CP*CQ₁))
    let amplitude := 2*K₀*(6*CP*(H₂+H₀))
    ∃ f : Space × ℝ → Trace T Space, ContDiffOn ℝ ∞ f O' ∧
      (∀ x ∈ O', ∀ t : I, f x t = -F (t,x)) ∧
      (∀ x ∈ O', ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W x))
        (B x.1 t (W x t)+P x.1 t (f x t)) I (t:ℝ)) ∧
      ContDiffOn ℝ ∞ W O' ∧ ∀ m (t : I),
      let Jw (x : transverseLabelAngleRegion ℓ) := (α*g t)⁻¹ • orderedWordJet d (fun y => W y t) x.val m
      let Jκ (x : transverseLabelAngleRegion ℓ) := (α*g t)⁻¹ • orderedWordJet d
        (fun y => κ ((t,X (t,y.1)),y.2)) x.val m
      (MemLp Jw 2 ν₂ ∧ MemLp Jw ∞ ν₀ ∧ lpNorm Jw 2 ν₂+lpNorm Jw ∞ ν₀ ≤ amplitude*weight m A radius) ∧
      (MemLp Jκ 2 ν₂ ∧ MemLp Jκ ∞ ν₀ ∧
        lpNorm Jκ 2 ν₂+lpNorm Jκ ∞ ν₀ ≤ (6*CQ*amplitude)*weight m A (max r radius)) := by
  intro I O' S d P B pull F ν₂ ν₀ hQ hQ₁ hF hFrame hD hD₁ hV hH hFiber hRange hEq hRate
    hHistory hκ hBounds hProp hJets hForce coercivity Amax K D₀ K₀ CP radius amplitude
  have hOpen : IsOpen O' := hO.prod isOpen_univ
  have hRegion : transverseLabelAngleRegion ℓ ⊆ O' := fun _ hx => ⟨hCover hx.1,mem_univ _⟩
  have hCover' : Metric.closedBall (0:Space) (ℓ/2) ×ˢ Icc 0 (2*Real.pi) ⊆ O' :=
    Set.prod_mono hCover (subset_univ _)
  obtain ⟨f,hf,hRead,hODE⟩ := closedProfile_exists_unprojectedForceTrace_of_sameTrajectory
    hT hO X v b c ell σ G R Q Q₁ W hEq hRange hRate hF
  let src (m : ℕ) (t : I) (x : transverseLabelAngleRegion ℓ) :=
    (g t)⁻¹ • orderedWordJet d (fun y => f y t) x.val m
  have hSrc (m : ℕ) (t : I) : MemLp (src m t) 2 ν₂ ∧ MemLp (src m t) ∞ ν₀ ∧
      lpNorm (src m t) 2 ν₂+lpNorm (src m t) ∞ ν₀ ≤ (α*(H₂+H₀))*weight m A rf := by
    have hSmooth := hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun y : Space × ℝ => ((t:ℝ),y)) O' S from fun _ hy => ⟨t.property,hy⟩)
    obtain ⟨hLp₂,hCap₂,hLp₀,hCap₀⟩ := hForce m t
    obtain ⟨hMem₂,hMem₀,hCap⟩ := closedProfile_unprojectedForceTrace_zeroJet_bounds hα hOpen hRegion
      g f F t (hg t) m (H₂*weight m A rf) (H₀*weight m A rf) hSmooth (fun x hx => hRead x hx t)
      hLp₂ hCap₂ hLp₀ hCap₀
    exact ⟨hMem₂,hMem₀,hCap.trans_eq (by rw [← add_mul,← mul_assoc])⟩
  have hZero (m : ℕ) : (fun x : transverseLabelAngleRegion ℓ => orderedWordJet d (fun _ => (0:E)) x.val m) = 0 := by
    funext x
    apply PiLp.ext
    intro v
    exact congrFun (orderedDerivative_zero (List.ofFn (d ∘ v))) x.val
  let Q' (x : Space × ℝ) := Q x.1
  let Q₁' (x : Space × ℝ) := Q₁ x.1
  have hQ' : ContDiffOn ℝ ∞ Q' O' := hQ.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hQ₁' : ContDiffOn ℝ ∞ Q₁' O' := hQ₁.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  obtain ⟨hW,hWbounds,hκbounds⟩ := transverse_physicalParameterCarleman_of_prescribedTrace
    s hC hKf hL hGap hQmax hQ₁max hJ hA hr hrf (show (0:ℝ) ≤ 0 by rfl) hCQ hCQ₁
    (mul_nonneg hα.le (add_nonneg h₂ h₀)) (show (0:ℝ) ≤ 0 by rfl) g hg hgHistory hℓ hOpen hCover'
    Q' Q₁' (fun x => V x.1) (fun x => H x.1) f (fun _ => (0:E)) W hQ' hQ₁' hf contDiffOn_const
    (fun x hx => hFrame x.1 hx.1) (fun x hx => hD x.1 hx.1) (fun x hx => hD₁ x.1 hx.1)
    (fun x hx => hV x.1 hx.1) (fun x hx => hH x.1 hx.1) (fun x hx => hFiber x.1 hx.1)
    (fun x hx => (hBounds x.1 hx.1).1) (fun x hx => (hBounds x.1 hx.1).2)
    (fun x hx => hProp x.1 hx.1) hJets hSrc (fun m => by
      let u (x : transverseLabelAngleRegion ℓ) := orderedWordJet d (fun _ => (0:E)) x.val m
      change lpNorm u 2 ν₂+lpNorm u ∞ ν₀ ≤ 0*weight m A 0
      rw [show u = 0 from hZero m]
      simp)
    (fun x hx => ⟨fun hs => (hHistory x hx).1 hs |>.trans (smul_zero _).symm, (hHistory x hx).2, hODE x hx⟩)
  refine ⟨f,hf,hRead,hODE,hW,?_⟩
  intro m t Jw Jκ
  have hm : (α*g t)⁻¹ = α⁻¹*(g t)⁻¹ := by field_simp [hα.ne', (hg t).ne']
  let u (x : transverseLabelAngleRegion ℓ) := (g t)⁻¹ • orderedWordJet d (fun y => W y t) x.val m
  let k (x : transverseLabelAngleRegion ℓ) := (g t)⁻¹ • orderedWordJet d (fun y => Q y.1 t (W y t)) x.val m
  have hReadW : Jw = α⁻¹ • u := by funext x; simp only [Jw,u,hm,Pi.smul_apply,mul_smul]
  have hReadκ : Jκ = α⁻¹ • k := by
    funext x
    have he : orderedWordJet d (fun y => κ ((t,X (t,y.1)),y.2)) x.val m =
        orderedWordJet d (fun y => Q y.1 t (W y t)) x.val m := by
      apply PiLp.ext
      intro v
      exact orderedDerivative_congr hOpen _ (fun y hy => hκ y hy t) (hRegion x.property)
    simp only [Jκ,k,he,hm,Pi.smul_apply,mul_smul]
  obtain ⟨hLu₂,hLu₀,hBu⟩ := hWbounds m t
  obtain ⟨hLk₂,hLk₀,hBk⟩ := hκbounds m t
  rw [hReadW,hReadκ]
  refine ⟨applyAmplitudeInverse hα hLu₂ hLu₀ (hBu.trans_eq ?_),
    applyAmplitudeInverse hα hLk₂ hLk₀ (hBk.trans_eq ?_)⟩
  · simp only [amplitude,zero_add]
    ring
  · simp only [amplitude,zero_add]
    ring

end ChaplyginBlowup.Acoustic
