import ChaplyginBlowup.SoundProfileInteriorFirstOrder
import ChaplyginBlowup.SoundProfileExteriorFirstOrderRadial
import ChaplyginBlowup.PreparedPacketRadialMargins
import ChaplyginBlowup.SoundProfileResidualClosedRepresentative

/-! Assemble the radial budget on the same finite field and normalized
residual. The leading wave, higher profiles, and exterior mean are paid
at their distinct rates on the original transported packet and weight. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 15000000 in
theorem ClosedSoundProfilePrefix.preparedRadialMargin : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead Cmass ε : ℝ}
      {N : ℕ} (hN : 2 ≤ N) {X normal A v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • A z.1,0)))
      (hT : 0 < T) (ha : 1 < a) (ha' : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq)
      (hd : 0 < d) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
      (hV : 0 ≤ V) (hKc : 0 ≤ Kc) (hDₐ : 0 ≤ Dₐ) (hDφ : 0 ≤ Dφ) (hF : 0 ≤ F)
      (hAl : 0 ≤ Alead) (hMass : 0 ≤ Cmass) (hε : 0 ≤ ε)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hr : 0 < (ℓ/2)*L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
      (hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖)
      (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space) (Q : SoundProfile)
      (B : ℝ → ℝ) (hB : Measurable B) (hBM : AntitoneOn B (Ioi 0)) (hB₀ : ∀ y, 0 ≤ B y),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let r := (ℓ/2)*L
      let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
      let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
      let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
      let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
      let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
      let E := (2*(F*Dₐ)+15*C*(1+Dφ)+Cmass/d)*freq⁻¹
      let M := (5+(1+V+Kc)/d+Kc*(1+V)/d^2)*H*(freq^2)⁻¹
      let μ := (volume : Measure ℝ).restrict (Ioi 0)
      let W := (ENNReal.ofReal T)^(3/4:ℝ)
      let budget (J : ℝ → ℝ) := eLpNorm J 1 μ+W*eLpNorm J 4 μ
      let Bpkt := ENNReal.ofReal (2*r)+W*(ENNReal.ofReal (2*r))^(1/4:ℝ)
      let Btail := ENNReal.ofReal (R*(1+(a-1)⁻¹))+W*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))
      let χ := (Iio (2*r)).indicator (fun _ : ℝ => (1:ℝ))
      let D := B+((Alead+E) • χ+M • radialPowerEnvelope a R)
      EqOn (fun z => (v₁ z,c₁ z)) U S →
      (∀ z ∈ S, DifferentiableAt ℝ v₁ z ∧ DifferentiableAt ℝ c₁ z) →
      EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z)) (Q ∘ phaseGraph freq φ) S →
      (∀ z ∈ S, |(Q (phaseGraph freq φ z)).snd| ≤ Cmass) →
      EqOn (soundResidual v c) 0 S →
      (∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ v z ∧ d ≤ c z ∧ d ≤ c₁ z ∧
        ‖v z‖ ≤ V ∧ ‖v₁ z‖ ≤ V ∧ ‖fderiv ℝ c z‖ ≤ Kc) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, ‖x‖ ≤ r →
        let z : SpaceTime := (t,x)
        DifferentiableAt ℝ A z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
        ‖fderiv ℝ A z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
        2*(|deriv f (freq*φ z)| * ‖A z‖*‖fderiv ℝ φ z‖) ≤ Alead) →
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ B ‖x‖) →
      budget B ≤ ENNReal.ofReal (ε/2) →
      ENNReal.ofReal Alead*Bpkt ≤ ENNReal.ofReal (ε/8) →
      ENNReal.ofReal E*Bpkt+ENNReal.ofReal M*Btail ≤ ENNReal.ofReal (ε/8) →
      Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ y, 0 ≤ D y) ∧
        (∀ t ∈ Ioo (0:ℝ) T, ∀ x i, newtonFirstOrderCoefficients c₁ v₁ (t,x) i ≤ D ‖x‖) ∧
        budget D ≤ ENNReal.ofReal (3*ε/4) := by
  obtain ⟨C₀,hC₀,outside⟩ := ClosedSoundProfilePrefix.firstOrderCoefficients_outside_packet
  refine ⟨C₀,hC₀,?_⟩
  intro T a R ℓ L freq d V Kc Peak Dₐ Dφ F Alead Cmass ε N hN X normal A v K c φ f amp P hT ha ha' hR hf
    hd hPeak hAmp hV hKc hDₐ hDφ hF hAl hMass hε Y hL hr hK hXY hX c₁ v₁ Q B hB hBM hB₀
    S r U Bword Bflow C H E M μ W budget Bpkt Btail χ D hAgree hDiff hJet hQ hExact hField hWave hParent hBase hLead hSmall
  have hf₀ := zero_lt_one.trans_le hf
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (P.preparedLevelReadouts hT hPeak hAmp).2.1
  have hH : 0 ≤ H := by
    have hSum : 0 ≤ ∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1) :=
      Finset.sum_nonneg fun i _ => add_nonneg (P.caps_nonneg i 0).1 (P.caps_nonneg i 1).1
    dsimp only [H,weight]
    have h₁ : 0 ≤ P.r := zero_le_one.trans P.radius_one_le
    positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hRes := soundResidual_eqOn_normalizedProfile_of_closed_representative hT hf₀.ne' N U v₁ c₁ φ Q hDiff hAgree hJet
  refine preparedPacket_radialCoefficientCover_with_margin ha (zero_lt_one.trans_le hR) hr hAl hE hM hε
    c c₁ v v₁ B hB hBM hB₀ hParent hBase hLead hSmall ?_ ?_
  · intro t ht x hx
    let z : SpaceTime := (t,x)
    have hz : z ∈ S := ⟨Ioo_subset_Icc_self ht,mem_univ _⟩
    obtain ⟨hc,hv,hLo,hLo₁,_,_,_⟩ := hField z hz
    obtain ⟨hA',hφ,hf',hDA,hDphi,hfval,hFast⟩ := hWave t ht x hx
    have hParentMass : relativeMassResidual (fun q => (c q)⁻¹) v z = 0 := by
      rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div (hd.trans_le hLo).ne',hExact hz]
      simp
    have hMass₁ := abs_relativeMassResidual_le_of_normalized_soundResidual hd hLo₁ hf₀ (hRes hz) (hQ z hz)
    have hMassDiff : |relativeMassResidual (fun q => (c₁ q)⁻¹) v₁ z-
        relativeMassResidual (fun q => (c q)⁻¹) v z| ≤ (freq⁻¹)^N*(Cmass/d) := by
      simpa only [hParentMass,sub_zero] using hMass₁
    have hin := P.firstOrderCoefficients_of_completedPacket hN hT hf hPeak hAmp t ht x c₁ v₁
      hAgree hA' hφ hf' hDA hDphi hfval hc hv hMassDiff
    have hFreq : (freq⁻¹)^N ≤ freq⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ hf₀ (by simpa only [pow_one] using pow_le_pow_right₀ hf (show 1 ≤ N by omega))
    refine hin.trans ((add_le_add (add_le_add hFast le_rfl)
      (mul_le_mul_of_nonneg_right hFreq (div_nonneg hMass hd.le))).trans_eq ?_)
    dsimp only [E]
    ring
  · intro t ht x hx
    have hz : (t,x) ∈ S := ⟨Ioo_subset_Icc_self ht,mem_univ _⟩
    obtain ⟨hc,hv,hLo,hLo₁,hv₀,hv₁,hDc⟩ := hField _ hz
    have hout := outside hN P hT (zero_le_one.trans ha.le) ha' hR hf hd Y hL hK hXY hX c₁ v₁ hAgree
      t ht x hx hc hv hLo hLo₁ hv₀ hv₁ hDc
    exact hout.trans_eq (by dsimp only [M]; ring)

end ChaplyginBlowup.Acoustic
