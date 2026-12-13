import ChaplyginBlowup.SoundFirstAcousticProfile
import ChaplyginBlowup.SoundProfileLongitudinalStep
import ChaplyginBlowup.SoundProfileMeanAssembly
import ChaplyginBlowup.SoundProfileSlabRemainder
import ChaplyginBlowup.SoundLinearizedJetReflection
import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.Ray

/-! The actual leading two profiles start the Chaplygin expansion.
The phase and transverse amplitude satisfy the original ray equations.
The second profile uses the same zero-mean angle primitive as the
periodic Euler construction and the actual Chaplygin acoustic symbol. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 19000000 in
theorem exists_firstSoundProfileFamily {O : Set SpaceTime} (hO : IsOpen O)
    {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 1 < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {a : SpaceTime → Space}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O) (ha : ContDiffOn ℝ ∞ a O)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfP : Function.Periodic f P) (hf₀ : averageOf P f = 0) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let c (z : SpaceTime) := (Z z).snd
    let m := spatialGradient φ
    let K : SoundProfile := fun w => (f w.2 • a w.1,0)
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ c z ≠ 0 ∧ m z ≠ 0 ∧ ⟪m z,a z⟫ = 0) →
    (∀ z ∈ O, materialDerivative v a z = Ray.amplitudeRhs (velocityJacobian v z) (m z) (a z)) →
    ∃ V : ℕ → SoundProfile, V 1 = K ∧
      ContDiffOn ℝ ∞ (V 1) Ω ∧ ContDiffOn ℝ ∞ (V 2) Ω ∧
      (∀ z ∈ O, ∀ j ∈ ({1,2} : Set ℕ), Function.Periodic (fun θ => V j (z,θ)) P ∧
        averageOf P (fun θ => V j (z,θ)) = 0) ∧
      (∀ w ∈ Ω, profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) ∧
      (∀ z ∈ O, Function.Periodic (fun θ => profileLinearized Z K (z,θ)) P ∧
        averageOf P (fun θ => profileLinearized Z K (z,θ)) = 0) ∧
      (∀ w ∈ Ω, V 2 w = -phaseAcousticInverse (c w.1) (m w.1)
        (normalizedPrimitive P (fun θ => profileLinearized Z K (w.1,θ)) w.2)) ∧
      (∀ w ∈ Ω, (V 2 w).fst =
        (normalizedPrimitive P f w.2 *
          (fderiv ℝ c w.1 (0,a w.1)/c w.1-spatialDivergence a w.1)/‖m w.1‖^2) • m w.1) ∧
      (∀ w ∈ Ω, (V 2 w).snd =
        (2*⟪m w.1,velocityJacobian v w.1 (a w.1)⟫/(c w.1*‖m w.1‖^2))*
          normalizedPrimitive P f w.2) ∧
      EqOn (soundProfileCoefficient N 0 Z φ V) 0 Ω ∧
      EqOn (soundProfileCoefficient N 1 Z φ V) 0 Ω := by
  intro Ω v c m K hGeo hAmp
  let S (z : SpaceTime) := firstAcousticDrive v c a (m z) z
  let F := profileLinearized Z K
  let V₀ (_ : ℕ) := K
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have ha' : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => a w.1) Ω :=
    ha.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hK : ContDiffOn ℝ ∞ K Ω :=
    ((hf.comp contDiff_snd).contDiffOn.smul ha').prodMk contDiffOn_const
  have hdK (w : SpaceTime × ℝ) (hw : w ∈ Ω) :
      profileAngleDerivative K w = (deriv f w.2 • a w.1,0) := by
    have hDiff : DifferentiableAt ℝ K w :=
      (hK.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have hd := hDiff.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)
    have hl : HasDerivAt (fun θ => K (w.1,θ)) (profileAngleDerivative K w) w.2 := by
      simpa only [Function.comp_def,profileAngleDerivative,comp_apply,inr_apply] using hd.hasDerivAt
    have hr : HasDerivAt (fun θ => K (w.1,θ)) (deriv f w.2 • a w.1,0) w.2 :=
      (((hf.differentiable (by simp) w.2).hasDerivAt).smul_const (a w.1)).prodMk
        (hasDerivAt_const w.2 (0:ℝ))
    exact hl.deriv.symm.trans hr.deriv
  have hF (w : SpaceTime × ℝ) (hw : w ∈ Ω) : F w = f w.2 • S w.1 := by
    have hDiff : DifferentiableAt ℝ K w :=
      (hK.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have hD := hDiff.hasFDerivAt.comp w.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2)
    have hSlow : fderiv ℝ (fun z => K (z,w.2)) w.1 = profileSlowJet K w := hD.fderiv
    have hZ' := (hZ.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have ha₀ := (ha.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have hW : DifferentiableAt ℝ (fun z => K (z,w.2)) w.1 := hD.differentiableAt
    have hLin := soundLinearization_eq_firstJets hZ' hW
    rw [hSlow] at hLin
    change soundLinearization v c (fun z => f w.2 • a z) 0 w.1 = F w at hLin
    have hAmp' : materialDerivative v a w.1+velocityJacobian v w.1 (a w.1) = (S w.1).fst := by
      rw [hAmp w.1 hw.1]
      unfold S firstAcousticDrive Ray.amplitudeRhs
      abel
    exact hLin.symm.trans (soundLinearization_transverse_profile ha₀ hAmp' (f w.2))
  have hv : ContDiffOn ℝ ∞ v O := hZ.fst
  have hc : ContDiffOn ℝ ∞ c O := hZ.snd
  have hm : ContDiffOn ℝ ∞ m O := spatialGradient_contDiffOn hO hφ
  have hJS := (velocityJacobian_contDiffOn hO hv).clm_apply ha
  have hSize := (contDiff_norm_sq ℝ).comp_contDiffOn hm
  have hSize₀ (z : SpaceTime) (hz : z ∈ O) : ‖m z‖^2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (hGeo z hz).2.2.1)
  have hTwo : ContDiffOn ℝ ∞ (fun _ : SpaceTime => (2:ℝ)) O := contDiffOn_const
  have hCoeff := ((hTwo.mul (hm.inner ℝ hJS)).div hSize hSize₀).smul hm
  have hdC : ContDiffOn ℝ ∞ (fderiv ℝ c) O := hc.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hAx : ContDiffOn ℝ ∞ (fun z => ((0,a z) : SpaceTime)) O := contDiffOn_const.prodMk ha
  have hSc := (hdC.clm_apply hAx).sub
    (hc.mul (spatialDivergence_contDiffOn hO ha))
  have hS : ContDiffOn ℝ ∞ S O := hCoeff.prodMk hSc
  have hFS : ContDiffOn ℝ ∞ F Ω := ((hf.comp contDiff_snd).contDiffOn.smul
    (hS.comp contDiff_fst.contDiffOn (fun _ hw => hw.1))).congr hF
  have hMean (Y : SoundState) : averageOf P (fun θ => f θ • Y) = 0 := by
    rw [averageOf,intervalIntegral.integral_smul_const,smul_smul,
      show P⁻¹ * (∫ θ in 0..P, f θ) = 0 from hf₀,zero_smul]
  have hFP (z : SpaceTime) (hz : z ∈ O) :
      Function.Periodic (fun θ => F (z,θ)) P ∧ averageOf P (fun θ => F (z,θ)) = 0 := by
    have hEq : (fun θ => F (z,θ)) = fun θ => f θ • S z :=
      funext fun θ => hF (z,θ) ⟨hz,mem_univ θ⟩
    rw [hEq]
    exact ⟨fun θ => congrArg (· • S z) (hfP θ),hMean (S z)⟩
  have hFLong (w : SpaceTime × ℝ) (hw : w ∈ Ω) : ∃ b : ℝ, (F w).fst = b • m w.1 := by
    rw [hF w hw]
    exact ⟨f w.2*(2*⟪m w.1,velocityJacobian v w.1 (a w.1)⟫/‖m w.1‖^2),smul_smul _ _ _⟩
  obtain ⟨W,hW,hForm,hWP,_,hZero,hOne⟩ := exists_first_longitudinal_profile hO hP hN
    (V := V₀) (a := a) (f := fun w => f w.2) (d := fun w => deriv f w.2) hZ hφ
    hGeo (fun w hw => ⟨rfl,hdK w hw⟩) hFS hFP hFLong
  let V := Function.update V₀ 2 W
  have hV₁ : V 1 = K := Function.update_of_ne (by decide : (1:ℕ) ≠ 2) _ _
  have hV₂ : V 2 = W := Function.update_self _ _ _
  have hExp (w : SpaceTime × ℝ) (hw : w ∈ Ω) :
      V 2 w = -phaseAcousticInverse (c w.1) (m w.1) (normalizedPrimitive P f w.2 • S w.1) := by
    have hEq : (fun θ => F (w.1,θ)) = fun θ => f θ • S w.1 :=
      funext fun θ => hF (w.1,θ) ⟨hw.1,mem_univ θ⟩
    have hPrim : normalizedPrimitive P (fun θ => f θ • S w.1) w.2 =
        normalizedPrimitive P f w.2 • S w.1 := by
      simp only [normalizedPrimitive,averageOf,intervalIntegral.integral_smul_const,
        smul_smul,sub_smul]
      rfl
    rw [hV₂,hForm]
    change -phaseAcousticInverse (c w.1) (m w.1)
      (normalizedPrimitive P (fun θ => F (w.1,θ)) w.2) = _
    rw [hEq,hPrim]
  refine ⟨V,hV₁,hV₁.symm ▸ hK,hV₂.symm ▸ hW,?_,?_,hFP,?_,?_,?_,hZero,hOne⟩
  · intro z hz j hj
    simp only [mem_insert_iff,mem_singleton_iff] at hj
    rcases hj with rfl | rfl
    · rw [hV₁]
      have hKmean : (fun θ => K (z,θ)) = fun θ => f θ • ((a z,0) : SoundState) :=
        funext fun θ => by simp [K]
      exact ⟨fun θ => congrArg (fun s : ℝ => ((s • a z,0):SoundState)) (hfP θ),
        hKmean.symm ▸ hMean (a z,0)⟩
    · rw [hV₂]
      exact hWP z hz
  · rw [hV₁]
    exact hdK
  · intro w _
    rw [hV₂,hForm]
  · intro w hw
    rw [hExp w hw]
    have hN₀ := hSize₀ w.1 hw.1
    have hC₀ := (hGeo w.1 hw.1).2.1
    simp only [phaseAcousticInverse,Prod.fst_neg,Prod.smul_snd,smul_eq_mul,
      S,firstAcousticDrive,neg_smul,neg_div,neg_neg]
    congr 1
    field_simp [hC₀,hN₀]
  · intro w hw
    rw [hExp w hw]
    have hN₀ := hSize₀ w.1 hw.1
    have hC₀ := (hGeo w.1 hw.1).2.1
    simp only [phaseAcousticInverse,Prod.snd_neg,Prod.smul_fst,real_inner_smul_right,
      S,firstAcousticDrive,real_inner_self_eq_norm_sq,neg_div,neg_neg]
    field_simp [hC₀,hN₀]

set_option maxHeartbeats 21000000 in
theorem exists_firstSoundProfileFamily_on_closedSlab {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {N : ℕ} (hN : 1 < N) {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {m a : SpaceTime → Space} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfPer : Function.Periodic f p) (hf₀ : averageOf p f = 0) :
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let c (z : SpaceTime) := (Z z).snd
    let K : SoundProfile := fun w => (f w.2 • a w.1,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ a S →
    EqOn m (spatialGradient φ) O →
    (∀ z ∈ S, c z ≠ 0 ∧ m z ≠ 0) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ ⟪m z,a z⟫ = 0) →
    (∀ z ∈ O, materialDerivative v a z = Ray.amplitudeRhs (velocityJacobian v z) (m z) (a z)) →
    ∃ V : ℕ → SoundProfile, V 1 = K ∧
      ContDiffOn ℝ ∞ (V 1) (S ×ˢ univ) ∧ ContDiffOn ℝ ∞ (V 2) (S ×ˢ univ) ∧
      (∀ z ∈ S, ∀ j ∈ ({1,2} : Set ℕ), Function.Periodic (fun θ => V j (z,θ)) p ∧
        averageOf p (fun θ => V j (z,θ)) = 0) ∧
      (∀ w ∈ Ω, profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) ∧
      (∀ w ∈ Ω, (V 2 w).fst =
        (normalizedPrimitive p f w.2 *
          (fderiv ℝ c w.1 (0,a w.1)/c w.1-spatialDivergence a w.1)/‖m w.1‖^2) • m w.1) ∧
      (∀ w ∈ Ω, (V 2 w).snd =
        (2*⟪m w.1,velocityJacobian v w.1 (a w.1)⟫/(c w.1*‖m w.1‖^2))*
          normalizedPrimitive p f w.2) ∧
      EqOn (soundProfileCoefficient N 0 Z φ V) 0 Ω ∧
      EqOn (soundProfileCoefficient N 1 Z φ V) 0 Ω := by
  intro O S Ω v c K hZ hφ hm ha hmEq hNz hGeo hAmp
  have hOS : O ⊆ S := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hK : ContDiffOn ℝ ∞ K (S ×ˢ univ) :=
    ((hf.comp contDiff_snd).contDiffOn.smul
      (ha.comp contDiff_fst.contDiffOn (fun _ hw => hw.1))).prodMk contDiffOn_const
  obtain ⟨V₀,hV₀,_,_,hPer₀,hAngle,hFp,hForm,hVector,hScalar,hZero,hOne⟩ :=
    exists_firstSoundProfileFamily hO hp hN (hZ.mono hOS) (hφ.mono hOS) (ha.mono hOS) hf hfPer hf₀
      (fun z hz => ⟨(hGeo z hz).1,(hNz z (hOS hz)).1,hmEq hz ▸ (hNz z (hOS hz)).2,
        hmEq hz ▸ (hGeo z hz).2⟩)
      (fun z hz => hmEq hz ▸ hAmp z hz)
  let B (_ : ℕ) : SoundProfile := K
  have hKnown (z : SpaceTime) (θ : ℝ) : profileKnownForce 1 (m z) B (z,θ) = 0 := by
    simp only [profileKnownForce,profileLevelPairs,show (1:ℕ)-1 = 0 by decide,
      Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),
      Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 2),Finset.empty_product,
      Finset.filter_empty,Finset.sum_empty,add_zero]
  have hZeroVel : (0:SoundState).fst = 0 := rfl
  have hZeroPair : ((0:Space),(0:ℝ)) = (0:SoundState) := rfl
  obtain ⟨R,hR,hREq,_⟩ := exists_closedProfileSlabRemainder hT hp.le (n := 1) le_rfl
    (Z := Z) (m := m) (V := B) (W := K) (U := 0) hZ hm (fun _ _ => hK) hK contDiffOn_const
    (fun z hz => by
      simpa only [Pi.zero_apply,hZeroVel,inner_zero_right,zero_smul,hZeroPair,hKnown z,add_zero]
        using hFp z hz)
  let W : SoundProfile := fun w => -phaseAcousticInverse (c w.1) (m w.1)
    (normalizedPrimitive p (fun θ => R (w.1,θ)) w.2)
  let V := Function.update V₀ 2 W
  have hW : ContDiffOn ℝ ∞ W (S ×ˢ univ) :=
    longitudinalPrimitive_contDiffOn hT hp.le hZ.snd hm
      (fun z hz => (hNz z hz).1) (fun z hz => (hNz z hz).2) hR
  have hV₁ : V 1 = V₀ 1 := Function.update_of_ne (by decide : (1:ℕ) ≠ 2) _ _
  have hV₂ : V 2 = W := Function.update_self _ _ _
  have hEq : EqOn W (V₀ 2) Ω := by
    intro w hw
    have e : (fun θ => R (w.1,θ)) = fun θ => profileLinearized Z K (w.1,θ) := by
      funext θ
      have h := hREq (show (w.1,θ) ∈ Ω from ⟨hw.1,mem_univ θ⟩)
      simpa only [Pi.zero_apply,hZeroVel,inner_zero_right,zero_smul,hZeroPair,
        hKnown w.1,add_zero] using h
    change -phaseAcousticInverse (c w.1) (m w.1) (normalizedPrimitive p (fun θ => R (w.1,θ)) w.2) =
      V₀ 2 w
    rw [e,hmEq hw.1,hForm w hw]
  have hProp (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ)) :
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p ∧ averageOf p (fun θ => V j (z,θ)) = 0 := by
    have hKj : ContDiffOn ℝ ∞ (V j) (S ×ˢ univ) := by
      rcases show j = 1 ∨ j = 2 by simpa only [mem_insert_iff,mem_singleton_iff] using hj with rfl | rfl
      · rw [hV₁,hV₀]
        exact hK
      · rw [hV₂]
        exact hW
    apply closedProfileSlab_periodic_and_mean hT hp.le hKj.continuousOn
    intro z hz
    have he : (fun θ => V j (z,θ)) = fun θ => V₀ j (z,θ) := by
      rcases show j = 1 ∨ j = 2 by simpa only [mem_insert_iff,mem_singleton_iff] using hj with rfl | rfl
      · rw [hV₁]
      · rw [hV₂]
        exact funext fun θ => hEq ⟨hz,mem_univ θ⟩
    rw [he]
    exact hPer₀ z hz j hj
  refine ⟨V,hV₁.trans hV₀,by rw [hV₁,hV₀]; exact hK,by rw [hV₂]; exact hW,
    fun z hz j hj => hProp j hj z hz,by rw [hV₁]; exact hAngle,?_,?_,?_,?_⟩
  · intro w hw
    rw [hV₂,hEq hw,hmEq hw.1]
    exact hVector w hw
  · intro w hw
    rw [hV₂,hEq hw,hmEq hw.1]
    exact hScalar w hw
  · intro w hw
    have he := soundProfileCoefficient_congr_prefix (N := N) (k := 0) (Z := Z) (φ := φ)
      (V := V) (W := V₀) (fun j hj => Function.update_of_ne (show j ≠ 2 by omega) _ _)
    rw [he]
    exact hZero hw
  · intro w hw
    have hNear : W =ᶠ[𝓝 w] V₀ 2 := Filter.mem_of_superset (hΩ.mem_nhds hw) hEq
    have hD := hNear.fderiv_eq (𝕜 := ℝ)
    have hφd := ((hφ.mono hOS).contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have he := soundProfileCoefficient_congr_fastSymbol (show 1 ≤ (1:ℕ) by decide) hN hφd
      (hGeo w.1 hw.1).1 (V := V) (W := V₀)
      (fun j hj => Function.update_of_ne (show j ≠ 2 by omega) _ _)
      (by simp only [hV₂,profileAngleDerivative,hD])
    exact he.trans (hOne hw)

end ChaplyginBlowup.Acoustic
