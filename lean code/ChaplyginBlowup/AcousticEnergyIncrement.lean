import ChaplyginBlowup.AcousticSmoothNorms

/-! Estimate the change in acoustic energy on any subinterval in the presence of forcing. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem paired_integrals (τ : Measure ℝ) {D W : SpaceTime → ℝ}
    (hd : AEStronglyMeasurable D (τ.prod volume)) (hw : AEStronglyMeasurable W (τ.prod volume)) :
    ‖∫ t, ∫ x, (D (t,x)+W (t,x)) ∂volume ∂τ‖ₑ ≤
      (∫⁻ z, ‖D z‖ₑ ∂τ.prod volume) + ∫⁻ z, ‖W z‖ₑ ∂τ.prod volume := by
  calc
    _ ≤ ∫⁻ t, ‖∫ x, (D (t,x)+W (t,x)) ∂volume‖ₑ ∂τ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t, ∫⁻ x, (‖D (t,x)‖ₑ+‖W (t,x)‖ₑ) ∂volume ∂τ := by
      apply lintegral_mono
      intro t
      exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (fun x => enorm_add_le _ _))
    _ = ∫⁻ z, (‖D z‖ₑ+‖W z‖ₑ) ∂τ.prod volume := (lintegral_prod _ (hd.enorm.add hw.enorm)).symm
    _ = _ := lintegral_add_left' hd.enorm _

theorem gradient_sum {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Space) :
    gradient (fun y => f y+g y) x = gradient f x+gradient g x := by
  simp only [gradient,fderiv_fun_add (hf x) (hg x),map_add]

/-- Change of the physical total energy on the given closed interval. Only the bounds
on this interval enter. The two source potentials have their actual Sobolev representatives
and are spatially differentiable here, before passage to the energy class. -/
theorem CompactAcousticOn.energy_increment {a b cMin cMax : ℝ} (hab : a ≤ b) (h₀ : 0 < cMin)
    {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (h : CompactAcousticOn (Icc a b) c p ψ (f+g) (G+H) v)
    (hc : ∀ t ∈ Icc a b, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x))
    (ht : ∀ t ∈ Icc a b, ∀ x : Space, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hf : ∀ t ∈ Icc a b, Differentiable ℝ (fun x => f (t,x)))
    (hg : ∀ t ∈ Icc a b, Differentiable ℝ (fun x => g (t,x)))
    (hF : (Variables.ofFields G f).Sobolev (volume.restrict (Icc a b)))
    (hH : (Variables.ofFields H g).Sobolev (volume.restrict (Icc a b))) :
    let τ := volume.restrict (Icc a b)
    let U := Variables.ofFields p ψ
    let F := Variables.ofFields G f
    let V := Variables.ofFields H g
    ‖totalEnergy c p ψ v b-totalEnergy c p ψ v a‖ₑ ≤
      ENNReal.ofReal ((cMin^2)⁻¹+3*cMax^2+1) *
        (2*eLpNorm B 1 (volume.restrict (Ioi 0))*(localEnergy τ U.size)^2) +
      9*ENNReal.ofReal (workConstant cMin cMax) *
        (peakNorm τ U.kinetic*ordinaryNorm τ F.kinetic+localEnergy τ U.size*sourceNorm τ V.kinetic) := by
  intro τ U F V
  let D (z : SpaceTime) := coefficientRate (c z) (timePartial c z) (fderiv ℝ v z (1,0)) (U.q z) (p z)
  let W := energyWork c v U (F+V)
  have hQ (z : SpaceTime) : U.q z = spatialGradient ψ z :=
    (spatialGradient_slice (h.potential.differentiable (by simp) z)).symm
  have hU : U.Sobolev τ := by
    obtain ⟨K,hK,hS⟩ := h.support
    exact Variables.sobolev_ofFields τ h.pressure.continuous.aestronglyMeasurable h.potential
      (Eventually.of_forall fun t => hK.of_isClosed_subset (isClosed_tsupport _) (fun _ hx => hS t (.inr hx)))
  have hD : AEStronglyMeasurable D (τ.prod volume) := by
    have hdv : Continuous (fun z : SpaceTime => fderiv ℝ v z (1,0)) :=
      ((h.velocity.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    have hc' := h.sound.continuous
    have dc := (smooth_timePartial h.sound).continuous
    have dq := (smooth_spatialGradient h.potential).continuous
    have hp := h.pressure.continuous
    dsimp only [D,coefficientRate]
    simp_rw [hQ]
    apply Continuous.aestronglyMeasurable
    exact continuous_const.mul (((((dc.div (hc'.pow 2) (fun z => pow_ne_zero _ (h.nonzero z))).neg).mul
      (dq.norm.pow 2)).add (((continuous_const.mul (hc'.pow 2)).mul dc).mul (hp.pow 2))).sub
      ((continuous_const.mul hp).mul (hdv.inner dq)))
  have hW : AEStronglyMeasurable W (τ.prod volume) := by
    have hc' := h.sound.continuous.aestronglyMeasurable (μ := τ.prod volume)
    have hv' := h.velocity.continuous.aestronglyMeasurable (μ := τ.prod volume)
    have hvf : AEStronglyMeasurable (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) (τ.prod volume) :=
      (h.sound.continuous.measurable.inv.aestronglyMeasurable.smul hU.q_meas).sub (hU.p_meas.smul hv')
    have hsf : AEStronglyMeasurable (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)) (τ.prod volume) :=
      (((hc'.aemeasurable.pow_const 3).aestronglyMeasurable).mul hU.p_meas).sub (hv'.inner hU.q_meas)
    exact (hvf.inner (hF.q_meas.add hH.q_meas)).add (hsf.mul (hF.p_meas.add hH.p_meas))
  have tmem : ∀ᵐ z : SpaceTime ∂τ.prod volume, z.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Icc)
  have cb := tmem.mono fun z hz => hc z.1 hz z.2
  have tb := tmem.mono fun z hz => ht z.1 hz z.2
  have coef := spacetime_coefficientRate τ h₀ c v U B (cb.mono fun _ h' => ⟨h'.1,h'.2.1⟩)
      (tb.mono fun _ h' => h'.1) (tb.mono fun _ h' => h'.2) hm hn
  have work := mixed_source_work τ h₀ zero_lt_one c v cb U F V hU hF hH
  have wle : (∫⁻ z, ‖W z‖ₑ ∂τ.prod volume) ≤
      ∫⁻ z, ‖W z‖ₑ+‖momentumWork 1 U (F+V) z‖ₑ ∂τ.prod volume :=
    lintegral_mono fun z => le_add_of_nonneg_right (show 0 ≤ ‖momentumWork 1 U (F+V) z‖ₑ from bot_le)
  have rate : energyRateOn c p ψ (f+g) (G+H) v =ᵐ[τ] fun t => ∫ x, D (t,x)+W (t,x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with t hI
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only [D,W,energyWork,Variables.ofFields,Pi.add_apply]
    change _ = coefficientRate _ _ _ (gradient (fun y => ψ (t,y)) x) _ +
      (⟪vectorFlux _ _ (gradient (fun y => ψ (t,y)) x) _,gradient (fun y => f (t,y)) x+gradient (fun y => g (t,y)) x⟫ +
      scalarFlux _ _ (gradient (fun y => ψ (t,y)) x) _*(G (t,x)+H (t,x)))
    rw [spatialGradient_slice (h.potential.differentiable (by simp) (t,x)),gradient_sum (hf t hI) (hg t hI)]
    rw [show U.p (t,x) = p (t,x) from rfl]
    ring
  have balance := (h.slab_balances hab Subset.rfl (R := 1) zero_lt_one).2.1
  rw [← balance,integral_congr_ae rate]
  exact (paired_integrals τ hD hW).trans (add_le_add coef (wle.trans work))

private theorem sobolev_mono {τ σ : Measure ℝ} {F : Variables ℝ} (hf : F.Sobolev σ) (h : τ ≤ σ) : F.Sobolev τ := by
  have hp := Measure.prod_mono h (le_refl (volume : Measure Space))
  exact ⟨hf.p_meas.mono_measure hp,hf.q_meas.mono_measure hp,hf.potential_meas.mono_measure hp,
    hf.slices.filter_mono (ae_mono h)⟩

private theorem shell_mono {τ σ : Measure ℝ} (h : τ ≤ σ) (F : SpaceTime → ℝ) (j : ℤ) :
    shellL2 τ F j ≤ shellL2 σ F j :=
  eLpNorm_mono_measure _ (Measure.restrict_mono Subset.rfl (Measure.prod_mono h (le_refl (volume : Measure Space))))

private theorem localEnergy_mono {τ σ : Measure ℝ} (h : τ ≤ σ) (F : SpaceTime → ℝ) :
    localEnergy τ F ≤ localEnergy σ F :=
  iSup_mono (fun j => mul_le_mul_right (shell_mono h F j) _)

private theorem sourceNorm_mono {τ σ : Measure ℝ} (h : τ ≤ σ) (F : SpaceTime → ℝ) :
    sourceNorm τ F ≤ sourceNorm σ F :=
  ENNReal.tsum_le_tsum (fun j => mul_le_mul_right (shell_mono h F j) _)

/-- Supremum over all time endpoints, with every source norm taken on the original window. -/
theorem CompactAcousticOn.energy_window {a T cMin cMax : ℝ} (h₀ : 0 < cMin)
    {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (h : CompactAcousticOn (Icc a T) c p ψ (f+g) (G+H) v)
    (hc : ∀ t ∈ Icc a T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x))
    (ht : ∀ t ∈ Icc a T, ∀ x : Space, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hf : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => f (t,x)))
    (hg : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => g (t,x)))
    (hF : (Variables.ofFields G f).Sobolev (volume.restrict (Icc a T)))
    (hH : (Variables.ofFields H g).Sobolev (volume.restrict (Icc a T))) :
    let τ := volume.restrict (Icc a T)
    let U := Variables.ofFields p ψ
    let F := Variables.ofFields G f
    let V := Variables.ofFields H g
    (⨆ t : Icc a T, ENNReal.ofReal (totalEnergy c p ψ v t)) ≤ ENNReal.ofReal (totalEnergy c p ψ v a) +
      (ENNReal.ofReal ((cMin^2)⁻¹+3*cMax^2+1) *
        (2*eLpNorm B 1 (volume.restrict (Ioi 0))*(localEnergy τ U.size)^2) +
      9*ENNReal.ofReal (workConstant cMin cMax) *
        ((⨆ t : Icc a T, kineticL2 p ψ t)*ordinaryNorm τ F.kinetic+localEnergy τ U.size*sourceNorm τ V.kinetic)) := by
  intro τ U F V
  apply iSup_le
  intro t
  let σ := volume.restrict (Icc a (t:ℝ))
  have hsub : Icc a (t:ℝ) ⊆ Icc a T := fun _ hs => ⟨hs.1,hs.2.trans t.property.2⟩
  have hle : σ ≤ τ := Measure.restrict_mono_set volume hsub
  have hs : CompactAcousticOn (Icc a (t:ℝ)) c p ψ (f+g) (G+H) v :=
    ⟨h.sound,h.nonzero,h.velocity,h.pressure,h.potential,h.support,fun s hs' => h.pressure_eq s (hsub hs'),
      fun s hs' => h.potential_eq s (hsub hs')⟩
  have H₁ := hs.energy_increment t.property.1 h₀ (fun s hs' => hc s (hsub hs')) (fun s hs' => ht s (hsub hs'))
    hm hn (fun s hs' => hf s (hsub hs')) (fun s hs' => hg s (hsub hs')) (sobolev_mono hF hle) (sobolev_mono hH hle)
  have hpk : peakNorm σ U.kinetic ≤ ⨆ s : Icc a T, kineticL2 p ψ s :=
    (essSup_mono_measure' (f := fun s => eLpNorm (fun x => U.kinetic (s,x)) 2 volume) hle).trans
      (peakNorm_le_window a T U.kinetic)
  have he := localEnergy_mono hle U.size
  have ho : ordinaryNorm σ F.kinetic ≤ ordinaryNorm τ F.kinetic := lintegral_mono' hle (fun _ => le_rfl)
  have hw := sourceNorm_mono hle V.kinetic
  let e := totalEnergy c p ψ v
  have e₀ : ENNReal.ofReal (e t) ≤ ENNReal.ofReal (e a) + ‖e t-e a‖ₑ := by
    rw [← ofReal_norm,Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (e t-e a)] : e t ≤ e a+|e t-e a|)).trans
      ENNReal.ofReal_add_le
  apply e₀.trans
  apply add_le_add_right
  refine H₁.trans (add_le_add (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' he 2) _) _) ?_)
  exact mul_le_mul_right (add_le_add (mul_le_mul' hpk ho) (mul_le_mul' he hw)) _

end ChaplyginBlowup.Acoustic
