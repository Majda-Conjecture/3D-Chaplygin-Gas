import ChaplyginBlowup.SoundProfileClosedTransverseZeroGrade
import ChaplyginBlowup.SoundProfileTransverseActualMixedGrade
import ChaplyginBlowup.TransverseCylinderTopNorm

/-! Use the history and forward estimate as the initial time grade of
the mixed recurrence for the very same transverse profile. -/

noncomputable section

open Set ContinuousLinearMap MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational EulerLinearDuhamel DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

private theorem transverse_weight_le_of_radius_le {a r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (m : ℕ) :
    weight m a r ≤ weight m a s := by
  unfold weight
  gcongr

set_option maxHeartbeats 18000000 in
theorem exists_closedProfile_transversePhysicalMixed_of_history_and_actualForce :
    ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T p α Kh Kf L Qmax Q₁max J A r rf CQ CQ₁ H₂ H₀ ℓ w Rw Δ Jdet D Cv Cq Cb Cp θ : ℝ}
      (hT : 0 < T) (_ : 0 < α) (s : Icc (0:ℝ) T) (_ : 0 ≤ Kh) (_ : 0 < Kf) (_ : 0 ≤ L)
      (_ : 0 < 1-Kh*((s:ℝ)/Real.pi)^2) (_ : 0 ≤ Qmax) (_ : 0 ≤ Q₁max) (_ : 0 ≤ J)
      (_ : 0 ≤ A) (_ : 1 ≤ r) (_ : 0 ≤ rf) (_ : 0 ≤ CQ) (_ : 0 ≤ CQ₁) (_ : 0 ≤ H₂) (_ : 0 ≤ H₀)
      (_ : 0 < ℓ) (_ : 0 ≤ w) (_ : 0 < Rw) (_ : 0 ≤ D) (_ : 0 ≤ Cv) (_ : 0 ≤ Cq) (_ : 0 ≤ Cb) (_ : 0 ≤ Cp)
      (_ : 0 < θ) (_ : θ ≤ 1) (N : ℕ) (_ : 0 < N) {O K : Set Space}
      (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ Metric.closedBall 0 (ℓ/2))
      (_ : Metric.closedBall (0:Space) (ℓ/2) ⊆ O)
      (g : Trace T ℝ) (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ)
      (ell σ : SpaceTime × ℝ → ℝ) (G R : SoundProfile) (κ : SpaceTime × ℝ → Space)
      (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (V H : Space → Trace T (Space →L[ℝ] Space))
      (W : Space × ℝ → Trace T E),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let O' := O ×ˢ (univ : Set ℝ)
      let S' := I ×ˢ O'
      let d := transverseLabelAngleAxis
      let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
      let Q₁f (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q₁ z.2.1) z.1
      let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
      let B (z : ℝ × (Space × ℝ)) := -(2:ℝ) • (P z).comp (Q₁f z)
      let pull (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,X (z.1,z.2.1)),z.2.2)
      let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G (pull z)
      let Aflow (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        ((fderiv ℝ (fun x => Y (z.1,x)) (X (z.1,z.2.1))) (v (z.1,X (z.1,z.2.1))),0)
      let ν₂ := transverseWeightedLabelAngleMeasure ℓ w Rw
      let ν₀ := transverseLabelAngleMeasure ℓ
      (∀ t, 0 < g t) → (∀ t : I, t ≤ s → g t = 1) →
      ContDiffOn ℝ ∞ Q O → ContDiffOn ℝ ∞ Q₁ O →
      ContDiffOn ℝ ∞ Qf S' → ContDiffOn ℝ ∞ Q₁f S' → ContDiffOn ℝ ∞ P S' →
      ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set (Space × ℝ))) →
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) y, HasDerivWithinAt (fun u => X (u,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ y ∈ O, ∀ t : I, t ≤ s → Q₁ y t = (V y t).comp (Q y t)) →
      (∀ y ∈ O, ∀ t : I, t ≤ s → HasDerivWithinAt (traceExtension hT.le (Q y)) (Q₁ y t) I (t:ℝ)) →
      (∀ y ∈ O, ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension hT.le (Q₁ y))
        (-((traceExtension hT.le (H y) t).comp (traceExtension hT.le (Q y) t))) t) →
      (∀ y ∈ O, ∀ t : I, t ≤ s → ‖V y t‖ ≤ L) →
      (∀ y ∈ O, ∀ t : I, t ≤ s → ∀ u, ⟪H y t u,u⟫ ≤ Kh*‖u‖^2) →
      (∀ y ∈ O, ∀ t : I, ∀ u, ‖u‖ ≤ Kf*‖Q y t u‖) →
      (∀ y ∈ O, ∀ t : I, range (Q y t) = {u : Space | ⟪b (t,X (t,y)),u⟫ = 0}) →
      EqOn (fun z => -phaseTransverse (b (pull z).1) (R (pull z)).fst)
        (fun z => -phaseTransverse (b (pull z).1) (F z)) S' →
      (∀ y ∈ O, ∀ (t : I) β,
        let z : SpaceTime := (t,X (t,y))
        let P₀ := (Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint
        HasDerivWithinAt (traceExtension hT.le (W (y,β)))
          ((-(2:ℝ) • P₀.comp (Q₁ y t)) (W (y,β) t)-P₀ (phaseTransverse (b z) (R (z,β)).fst)) I (t:ℝ)) →
      (∀ x ∈ O', (0 < (s:ℝ) → totalTimeIntegral s.property.1
        (traceToLp s.property.1 (restrictTrace s.property.2 (W x))) = 0) ∧ ((s:ℝ) = 0 → W x s = 0)) →
      (∀ y ∈ O, ∀ (t : I) β, κ ((t,X (t,y)),β) = Q y t (W (y,β) t)) →
      (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) →
      (∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ‖Q y‖ ≤ Qmax ∧ ‖Q₁ y‖ ≤ Q₁max) →
      (∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B₀ : Trace T (E →L[ℝ] E)) (U : Evolution T hT.le B₀),
        (∀ t, B₀ t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
        ∀ l t : I, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J*g t/g l) →
      (∀ (t : I) (x : transverseLabelAngleRegion ℓ) m,
        ‖orderedWordJet d (fun y => Q y.1 t) x.val m‖ ≤ CQ*weight m A r ∧
        ‖orderedWordJet d (fun y => Q₁ y.1 t) x.val m‖ ≤ CQ₁*weight m A r) →
      (∀ (t : I) (j : ℕ), j < N → ∀ m,
        let u (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d (α*g t)⁻¹ F j t m x.val
        MemLp u 2 ν₂ ∧ lpNorm u 2 ν₂ ≤ H₂*weight m A rf ∧
        MemLp u ∞ ν₀ ∧ lpNorm u ∞ ν₀ ≤ H₀*weight m A rf) →
      (∀ (t : I) y, ‖X (t,y)-y‖ ≤ Δ) →
      (∀ (t : I) y, |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ Jdet) →
      (∀ (t : I) k, 0 < k → ∀ x, ‖iteratedFDeriv ℝ k (fun y => Y (t,y)) x‖ ≤ D*weight k A r) →
      (∀ (t : I) j, j < N → ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T Aflow j t) x.val m‖ ≤ Cv*weight m A r) →
      (∀ (t : I) j, j ≤ N → ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T Qf j t) x.val m‖ ≤ Cq*weight m A r) →
      (∀ (t : I) j, j < N → ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T B j t) x.val m‖ ≤ Cb*weight m A r ∧
        ‖orderedWordJet d (profileSlabTimeSlice T P j t) x.val m‖ ≤ Cp*weight m A r) →
      let coercivity := (1-Kh*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
      let Amax := 2*Kf*Q₁max
      let Kbase := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Qmax^2/coercivity))
      let D₀ := 1+Kbase*(Real.sqrt s*Amax)
      let K₀ := (1+J)*max (max 1 D₀) (2*(Kbase*Real.sqrt s+(T-(s:ℝ))))
      let CP := 6*Kf^2*CQ
      let radius := 2*max (max (16*r*(1+3*Kf^2*CQ^2)) rf) 0*(1+K₀*(6*CP*CQ₁))
      let Hb := 2*K₀*(6*CP*(H₂+H₀))
      let sMix := max r (max rf radius)
      let Fb := (2:ℝ)^N*(3*Cp*(H₂+H₀))
      let HW := (Fb+Hb)*(1+3*Cb*(2:ℝ)^N)^N
      let A' : ℕ → ℝ := Nat.rec A (fun _ a => a+θ*(1+a))
      let R' : ℕ → ℝ := Nat.rec sMix (fun _ r => 8*r)
      let loss (j : ℕ) := 4*R' j*Real.exp (Cshift*(1+A' j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*Cq*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*Cv*loss j)))
      let k (z : ℝ × (Space × ℝ)) := κ ((z.1,z.2.1),z.2.2)
      let Rout (j : ℕ) := 2*(r*((D+1)*(4*R' j)+2)*Real.exp (A' j))
      ∀ (t : I) j, j ≤ N → ∀ m,
        let jet := profileSlabTimeWordJet d (α*g t)⁻¹ k j t m
        MemLp jet 2 (profileCylinderMeasure w Rw) ∧
          lpNorm jet 2 (profileCylinderMeasure w Rw) ≤
            (((1+Δ/Rw)^(2*w)*Jdet)^(1/(2:ℝ≥0∞)).toReal*HJ j)*weight m (A' j) (Rout j) ∧
        MemLp jet ∞ (profileCylinderMeasure 0 Rw) ∧
          lpNorm jet ∞ (profileCylinderMeasure 0 Rw) ≤ HJ j*weight m (A' j) (Rout j) := by
  obtain ⟨Cshift,hCshift,hMixed⟩ := exists_closedProfile_transversePhysicalMixed_of_actualTrace (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro T p α Kh Kf L Qmax Q₁max J A r rf CQ CQ₁ H₂ H₀ ℓ w Rw Δ Jdet D Cv Cq Cb Cp θ hT hα s hKh hKf hL
    hGap hQmax hQ₁max hJ hA hr hrf hCQ hCQ₁ h₂ h₀ hℓ hw hRw hD hCv hCq hCb hCp hθ hθ₁ N hN O K hO hK hBall hCover
    g X Y v b c ell σ G R κ Q Q₁ V H W I S O' S' d Qf Q₁f P B pull F Aflow ν₂ ν₀
    hg hgHist hQ hQ₁ hQf hQ₁f hP hF hX hY hv hPath hYX hXY hFrame hRateQ hRateQ₁ hVel hCurv hFiber hRange
    hEq hRate hHistory hκ hOff hBounds hProp hJets hForce hDisp hDet hYJet hVJet hQJet hCoeff
    coercivity Amax Kbase D₀ K₀ CP radius Hb sMix Fb HW A' R' loss HJ k Rout
  let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
  have hSub : S' ⊆ I ×ˢ (univ : Set (Space × ℝ)) := prod_mono Subset.rfl (subset_univ _)
  have hRegion : transverseLabelAngleRegion ℓ ⊆ O' := fun _ hx => ⟨hCover hx.1,mem_univ _⟩
  obtain ⟨f,hf,hRead,hODE,hW,hBase⟩ := closedProfile_transverseZeroGrade_of_actualForce hT hα
    s hKh hKf hL hGap hQmax hQ₁max hJ hA (zero_lt_one.trans_le hr) hrf hCQ hCQ₁ h₂ h₀ g hg hgHist hℓ hO hCover
    X v b c ell σ G R κ Q Q₁ V H W hQ hQ₁ (hF.mono hSub) hFrame hRateQ hRateQ₁ hVel hCurv hFiber hRange hEq hRate
    hHistory (fun x hx t => hκ x.1 hx.1 t x.2) hBounds hProp hJets (fun m t => hForce t 0 hN m)
  have hK₀ : 0 ≤ K₀ := by
    dsimp only [K₀]
    exact mul_nonneg (by positivity) (le_trans (by norm_num : (0:ℝ) ≤ 1)
      ((le_max_left _ _).trans (le_max_left _ _)))
  have hCP : 0 ≤ CP := by dsimp only [CP]; positivity
  have hRadius : 0 ≤ radius := by
    dsimp only [radius]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (by positivity)
  have hHb : 0 ≤ Hb := by dsimp only [Hb]; positivity
  have hsMix : 1 ≤ sMix := hr.trans (le_max_left _ _)
  have hwr (m : ℕ) : weight m A r ≤ weight m A sMix :=
    transverse_weight_le_of_radius_le (zero_le_one.trans hr) (le_max_left _ _) m
  have hwf (m : ℕ) : weight m A rf ≤ weight m A sMix :=
    transverse_weight_le_of_radius_le hrf ((le_max_left _ _).trans (le_max_right _ _)) m
  have hwb (m : ℕ) : weight m A radius ≤ weight m A sMix :=
    transverse_weight_le_of_radius_le hRadius ((le_max_right _ _).trans (le_max_right _ _)) m
  have hForceCap (t : I) (j : ℕ) (hj : j < N) (m : ℕ) :
      let u (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d (α*g t)⁻¹ F j t m x.val
      (MemLp u 2 ν₂ ∧ lpNorm u 2 ν₂ ≤ (H₂+H₀)*weight m A sMix) ∧
      (MemLp u ∞ ν₂ ∧ lpNorm u ∞ ν₂ ≤ (H₂+H₀)*weight m A sMix) := by
    intro u
    obtain ⟨hu₂,hcap₂,hu₀,hcap₀⟩ := hForce t j hj m
    obtain ⟨huTop,htop⟩ := transverseLabelAngle_memLp_top_and_lpNorm_eq_weighted ℓ w Rw u hu₀
    have hWeight : 0 ≤ weight m A sMix := by unfold weight; positivity
    exact ⟨⟨hu₂,hcap₂.trans ((mul_le_mul_of_nonneg_left (hwf m) h₂).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₀) hWeight))⟩,
      ⟨huTop,htop.trans_le (hcap₀.trans ((mul_le_mul_of_nonneg_left (hwf m) h₀).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₂) hWeight)))⟩⟩
  have hBaseCap (t : I) (m : ℕ) :
      let u (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d (α*g t)⁻¹ Wf 0 t m x.val
      (MemLp u 2 ν₂ ∧ lpNorm u 2 ν₂ ≤ Hb*weight m A sMix) ∧
      (MemLp u ∞ ν₂ ∧ lpNorm u ∞ ν₂ ≤ Hb*weight m A sMix) := by
    intro u
    have hSlice : profileSlabTimeSlice T Wf 0 t = fun y => W y t := by
      funext y
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,Wf,traceExtension,
        projIcc_of_mem hT.le t.property, Subtype.eta]
    have he : u = fun x => (α*g t)⁻¹ • orderedWordJet d (fun y => W y t) x.val m := by
      funext x
      simp only [u,profileSlabTimeWordJet,hSlice]
    rw [he]
    obtain ⟨⟨hu₂,hu₀,hcap⟩,_⟩ := hBase m t
    obtain ⟨huTop,htop⟩ := transverseLabelAngle_memLp_top_and_lpNorm_eq_weighted ℓ w Rw _ hu₀
    have hc := hcap.trans (mul_le_mul_of_nonneg_left (hwb m) hHb)
    exact ⟨⟨hu₂,(le_add_of_nonneg_right lpNorm_nonneg).trans hc⟩,
      ⟨huTop,htop.trans_le ((le_add_of_nonneg_left lpNorm_nonneg).trans hc)⟩⟩
  have hReadκ (y : Space) (hy : y ∈ O) (t : I) (β : ℝ) :
      κ ((t,X (t,y)),β) = Qf (t,(y,β)) (Wf (t,(y,β))) := by
    simpa only [Qf,Wf,traceExtension,projIcc_of_mem hT.le t.property] using hκ y hy t β
  have hODE' (x : Space × ℝ) (hx : x ∈ O') (t : I) :
      HasDerivWithinAt (traceExtension hT.le (W x)) (B (t,x) (W x t)+P (t,x) (f x t)) I (t:ℝ) := by
    simpa only [B,P,Qf,Q₁f,traceExtension,projIcc_of_mem hT.le t.property] using hODE x hx t
  have hVCap (t : I) (j : ℕ) (hj : j < N) (m : ℕ) (x : transverseLabelAngleRegion ℓ) :=
    (hVJet t j hj m x).trans (mul_le_mul_of_nonneg_left (hwr m) hCv)
  have hQCap (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) (x : transverseLabelAngleRegion ℓ) :=
    (hQJet t j hj m x).trans (mul_le_mul_of_nonneg_left (hwr m) hCq)
  have hBCap (t : I) (j : ℕ) (hj : j < N) (m : ℕ) (x : transverseLabelAngleRegion ℓ) :=
    And.intro (((hCoeff t j hj m x).1).trans (mul_le_mul_of_nonneg_left (hwr m) hCb))
      (((hCoeff t j hj m x).2).trans (mul_le_mul_of_nonneg_left (hwr m) hCp))
  have hCommon (e : ℝ≥0∞) (he : 1 ≤ e) (t : I)
      (hSrc : ∀ j < N, ∀ m,
        let u (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d (α*g t)⁻¹ F j t m x.val
        MemLp u e ν₂ ∧ lpNorm u e ν₂ ≤ (H₂+H₀)*weight m A sMix)
      (hInit : ∀ m,
        let u (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d (α*g t)⁻¹ Wf 0 t m x.val
        MemLp u e ν₂ ∧ lpNorm u e ν₂ ≤ Hb*weight m A sMix) :=
    hMixed (p := p) (α := α) hT hO hK (hBall.trans hCover) hBall hRegion X Y v b c ell σ G κ Q Q₁ f W g
      hw hRw hA hr hsMix hD hCv hCq hCb hCp (add_nonneg h₂ h₀) hHb hθ hθ₁ hKf he
      hQ hQ₁ hf hW hQf hQ₁f hP hF hX hY hv hPath hYX hXY (fun x hx => hFiber x.1 hx.1)
      hRead hODE' hReadκ hOff t N (hDisp t) (hDet t) (hYJet t) (hVCap t) (hQCap t) (hBCap t) hSrc hInit
  intro t j hj m jet
  obtain ⟨hLp₂,hb₂⟩ := hCommon 2 (by norm_num) t (fun i hi k => (hForceCap t i hi k).1) (fun k => (hBaseCap t k).1) j hj m
  obtain ⟨hLpTop,hbTop⟩ := hCommon ⊤ le_top t (fun i hi k => (hForceCap t i hi k).2) (fun k => (hBaseCap t k).2) j hj m
  obtain ⟨hLp₀,hEqNorm⟩ := profileCylinder_memLp_top_and_lpNorm_eq_unweighted w Rw jet hLpTop
  refine ⟨hLp₂,hb₂,hLp₀,hEqNorm.trans_le ?_⟩
  simpa only [ENNReal.div_top,ENNReal.toReal_zero,Real.rpow_zero,one_mul] using hbTop

end ChaplyginBlowup.Acoustic
