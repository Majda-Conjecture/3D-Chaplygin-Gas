import ChaplyginBlowup.SoundProfileActualPacketFirstOrder
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.PreparedPacketTrialLowParameter

/-! The actual closed physical velocity keeps the leading fast
derivative separate from the inverse-frequency finite-profile tail. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

/-- A finite frequency gate pays only the small value and derivative
tails. The leading fast derivative is not included in either tail. -/
theorem preparedPacket_firstOrder_tails_le_one
    {freq F A Da Dφ C : ℝ} (hf : 1 ≤ freq) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hDa : 0 ≤ Da) (hDφ : 0 ≤ Dφ) (hC : 0 ≤ C)
    (hPay : F*A+F*Da+(5*C)*(1+Dφ)+C ≤ freq) :
    F*A*freq⁻¹+C*(freq^2)⁻¹ ≤ 1 ∧
      F*Da*freq⁻¹+(5*C)*(1+Dφ)*freq⁻¹ ≤ 1 := by
  have hp := zero_lt_one.trans_le hf
  have hFDa := mul_nonneg hF hDa
  have hFA := mul_nonneg hF hA
  have hGeometry : 0 ≤ (5*C)*(1+Dφ) :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (add_nonneg zero_le_one hDφ)
  have hValue : F*A+C ≤ freq := by linarith only [hPay,hFDa,hGeometry]
  have hDerivative : F*Da+(5*C)*(1+Dφ) ≤ freq := by linarith only [hPay,hFA,hC]
  have hSquare : freq ≤ freq^2 := by
    simpa only [pow_two] using le_mul_of_one_le_right hp.le hf
  have hInverse := inv_anti₀ hp hSquare
  have hInv := inv_nonneg.mpr hp.le
  constructor
  · calc
      _ ≤ F*A*freq⁻¹+C*freq⁻¹ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hInverse hC)
      _ = (F*A+C)*freq⁻¹ := (add_mul _ _ _).symm
      _ ≤ freq*freq⁻¹ := mul_le_mul_of_nonneg_right hValue hInv
      _ = 1 := mul_inv_cancel₀ hp.ne'
  · calc
      _ = (F*Da+(5*C)*(1+Dφ))*freq⁻¹ := (add_mul _ _ _).symm
      _ ≤ freq*freq⁻¹ := mul_le_mul_of_nonneg_right hDerivative hInv
      _ = 1 := mul_inv_cancel₀ hp.ne'

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 16000000 in
/-- Transfer the completed packet's first-order bounds to the same
physical velocity, including both time faces by continuity. -/
theorem ClosedSoundProfilePrefix.closedRepresentative_velocity_firstOrder
    {T w R Peak freq A Da Dφ F F₁ Vold Jold : ℝ} {N : ℕ}
    {X normal a v₀ : SpaceTime → Space} {K : Set Space} {c₀ φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v₀ z,c₀ z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hN : 2 ≤ N) (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Ctail := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    ContDiffOn ℝ ∞ v₀ S → ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ θ, |f θ| ≤ F ∧ |deriv f θ| ≤ F₁) →
    (∀ z ∈ O, ‖a z‖ ≤ A ∧ ‖fderiv ℝ a z‖ ≤ Da ∧ ‖fderiv ℝ φ z‖ ≤ Dφ) →
    (∀ z ∈ O, ‖v₀ z‖ ≤ Vold ∧ ‖velocityJacobian v₀ z‖ ≤ Jold) →
    ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ U) S →
    ∀ z ∈ S,
      ‖v z‖ ≤ Vold+(F*A*freq⁻¹+Ctail*(freq^2)⁻¹) ∧
      ‖velocityJacobian v z‖ ≤ Jold+(F*Da*freq⁻¹+F₁*A*Dφ+(5*Ctail)*(1+Dφ)*freq⁻¹) := by
  intro S O Bword Bflow Ctail V U hOld hA hφ hAngle hF hLeading hParent v hv hAgree
  let u (z : SpaceTime) := (∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)).fst
  have hSum : EqOn v (v₀+u) S := by
    intro z hz
    exact hAgree hz
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have interior : ∀ z ∈ O,
      ‖v z‖ ≤ Vold+(F*A*freq⁻¹+Ctail*(freq^2)⁻¹) ∧
      ‖velocityJacobian v z‖ ≤ Jold+(F*Da*freq⁻¹+F₁*A*Dφ+(5*Ctail)*(1+Dφ)*freq⁻¹) := by
    intro z hz
    have oldDiff := ((hOld.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have ampDiff := ((hA.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have phaseDiff := ((hφ.mono hOS).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have packet := P.actualPacket_firstOrder (A := A) (Dₐ := Da) (Dφ := Dφ) (F := F) (F₁ := F₁)
      hN hT hf hPeak hAmp z.1 hz.1 z.2 ampDiff phaseDiff
      (hAngle.differentiable (by simp) (freq*φ z))
      (hLeading z hz).1 (hLeading z hz).2.1 (hLeading z hz).2.2
      (hF (freq*φ z)).1 (hF (freq*φ z)).2
    have uDiff : DifferentiableAt ℝ u z := packet.1
    have uValue : ‖u z‖ ≤ F*A*freq⁻¹+Ctail*(freq^2)⁻¹ := packet.2.2.1
    have uDerivative : ‖fderiv ℝ u z‖ ≤ F*Da*freq⁻¹+F₁*A*Dφ+(5*Ctail)*(1+Dφ)*freq⁻¹ :=
      packet.2.2.2.2.1
    have slice : (fun y => v (z.1,y)) = (fun y => v₀ (z.1,y)+u (z.1,y)) :=
      funext fun y => hSum (show (z.1,y) ∈ S from ⟨Ioo_subset_Icc_self hz.1,mem_univ y⟩)
    have lift := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
    have oldSlice : DifferentiableAt ℝ (fun y : Space => v₀ (z.1,y)) z.2 :=
      oldDiff.comp z.2 lift.differentiableAt
    have uSlice : HasFDerivAt (fun y : Space => u (z.1,y))
        ((fderiv ℝ u z).comp (inr ℝ ℝ Space)) z.2 := by
      have h := uDiff.hasFDerivAt.comp z.2 lift
      simpa only [Function.comp_def] using h
    have jac : velocityJacobian v z = velocityJacobian v₀ z+
        (fderiv ℝ u z).comp (inr ℝ ℝ Space) := by
      change fderiv ℝ (fun y => v (z.1,y)) z.2 = _
      rw [slice]
      change fderiv ℝ ((fun y => v₀ (z.1,y))+(fun y => u (z.1,y))) z.2 = _
      rw [fderiv_add oldSlice uSlice.differentiableAt,uSlice.fderiv]
      rfl
    have inc : ‖(fderiv ℝ u z).comp (inr ℝ ℝ Space)‖ ≤
        F*Da*freq⁻¹+F₁*A*Dφ+(5*Ctail)*(1+Dφ)*freq⁻¹ :=
      ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_inr_le_one ℝ ℝ Space))).trans uDerivative
    constructor
    · rw [hSum (hOS hz)]
      exact (norm_add_le _ _).trans (add_le_add (hParent z hz).1 uValue)
    · rw [jac]
      exact (norm_add_le _ _).trans (add_le_add (hParent z hz).2 inc)
  have hCl : S ⊆ closure O := by
    simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Set.Subset.rfl]
  have hJac : Continuous (velocityJacobian v) :=
    (contDiffOn_univ.mp (velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn)).continuous
  have closedValue : IsClosed {z | ‖v z‖ ≤ Vold+(F*A*freq⁻¹+Ctail*(freq^2)⁻¹)} :=
    isClosed_le hv.continuous.norm continuous_const
  have closedJac : IsClosed {z | ‖velocityJacobian v z‖ ≤
      Jold+(F*Da*freq⁻¹+F₁*A*Dφ+(5*Ctail)*(1+Dφ)*freq⁻¹)} :=
    isClosed_le hJac.norm continuous_const
  intro z hz
  exact ⟨closure_minimal (fun q hq => (interior q hq).1) closedValue (hCl hz),
    closure_minimal (fun q hq => (interior q hq).2) closedJac (hCl hz)⟩

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 3600 in
set_option maxHeartbeats 16000000 in
/-- The low parameter is fixed by the parent and leading wave. The
completed-prefix cost occurs only in the later frequency gate. -/
theorem ClosedSoundProfilePrefix.closedRepresentative_velocity_lowParameter
    {Pparent E zScale Y : ℝ} (hP : 2 ≤ Pparent) (hE : 0 ≤ E) (hScale : 1 ≤ zScale)
    (hParentExp : Pparent ≤ Real.exp (E*zScale))
    (hRadiusPay : Real.exp (276*(2*E+2)*zScale) ≤ Y)
    {T w R Peak freq A Da Dφ F F₁ : ℝ} {N : ℕ}
    {X normal a v₀ : SpaceTime → Space} {K : Set Space} {c₀ φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v₀ z,c₀ z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hN : 2 ≤ N) (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) :
    let P₀ := 4*max (Pparent^2) (Real.exp (E*zScale))
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Ctail := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    ContDiffOn ℝ ∞ v₀ S → ContDiffOn ℝ ∞ a S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ θ, |f θ| ≤ F ∧ |deriv f θ| ≤ F₁) →
    (∀ z ∈ O, ‖a z‖ ≤ A ∧ ‖fderiv ℝ a z‖ ≤ Da ∧ ‖fderiv ℝ φ z‖ ≤ Dφ) →
    (∀ z ∈ O, ‖v₀ z‖ ≤ Pparent ∧ ‖velocityJacobian v₀ z‖ ≤ Pparent) →
    F₁*A*Dφ ≤ Real.exp (E*zScale) →
    F*A+F*Da+(5*Ctail)*(1+Dφ)+Ctail ≤ freq →
    ∀ v : SpaceTime → Space, ContDiff ℝ 2 v → EqOn v (Prod.fst ∘ U) S →
    2 ≤ P₀ ∧ Pparent ≤ P₀ ∧ Pparent^2 ≤ P₀ ∧ P₀^276 ≤ Y ∧
      ∀ z ∈ S, ‖v z‖+1 ≤ P₀ ∧ ‖velocityJacobian v z‖+1 ≤ P₀ := by
  intro P₀ S O Bword Bflow Ctail V U hOld hA hφ hAngle hF hLeading hParent hFast hTailGate v hv hAgree
  have low := preparedPacket_trialParameter_of_parent_and_leading_caps hP hE hScale hParentExp hRadiusPay
  let mid : SpaceTime := (T/2,0)
  have hMid : mid ∈ O := ⟨⟨by dsimp only [mid]; linarith only [hT],
    by dsimp only [mid]; linarith only [hT]⟩,mem_univ _⟩
  have leading := hLeading mid hMid
  have hCtail : 0 ≤ Ctail := mul_nonneg (Nat.cast_nonneg _)
    (P.preparedLevelReadouts hT hPeak hAmp).2.1
  have tails := preparedPacket_firstOrder_tails_le_one hf ((abs_nonneg (f 0)).trans (hF 0).1)
    ((norm_nonneg _).trans leading.1) ((norm_nonneg _).trans leading.2.1)
    ((norm_nonneg _).trans leading.2.2) hCtail hTailGate
  have readout := P.closedRepresentative_velocity_firstOrder (Vold := Pparent) (Jold := Pparent)
    hN hT hf hPeak hAmp hOld hA hφ hAngle hF hLeading hParent v hv hAgree
  refine ⟨low.1,low.2.1,low.2.2.1,low.2.2.2.1,?_⟩
  intro q hq
  have actual := readout q hq
  have valuePay : Pparent+(F*A*freq⁻¹+Ctail*(freq^2)⁻¹)+1 ≤ P₀ := by
    simpa only [add_zero] using low.2.2.2.2 (Jold := Pparent) (Jfast := 0)
      le_rfl (Real.exp_nonneg _) tails.1
  constructor
  · exact (add_le_add actual.1 le_rfl).trans valuePay
  · calc
      _ ≤ (Pparent+(F*Da*freq⁻¹+F₁*A*Dφ+(5*Ctail)*(1+Dφ)*freq⁻¹))+1 :=
        add_le_add actual.2 le_rfl
      _ = Pparent+F₁*A*Dφ+(F*Da*freq⁻¹+(5*Ctail)*(1+Dφ)*freq⁻¹)+1 := by ring
      _ ≤ P₀ := low.2.2.2.2 le_rfl hFast tails.2

end ChaplyginBlowup.Acoustic
