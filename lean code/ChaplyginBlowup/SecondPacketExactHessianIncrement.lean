import ChaplyginBlowup.PacketHessianIncrementOnSeedClock
import ChaplyginBlowup.SecondPacketPhysicalLeadingHessian
import ChaplyginBlowup.SecondPacketScheduledHistoryCost
import ChaplyginBlowup.ClosedPacketHessianAfterNewton
import ChaplyginBlowup.FirstPacketNewtonHessianAccuracy

/-! The finite and Newton tails of the same second packet pay the
quarter-frequency Hessian error. Its signed leading term uses the
old/early and late ray windows separately. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem quarter_frequency_hessian_tails {Q freq err μ : ℝ}
    (hQ : 1 ≤ Q) (scale : Q^4 = freq) (hμ : 0 < μ) (mach : μ⁻¹ ≤ Q)
    (non : 0 ≤ err) (accurate : err ≤ freq⁻¹) :
    let total := Q*(freq⁻¹+(freq^2)⁻¹)+(16*Q+18)*err
    total ≤ 36*(Q*freq⁻¹) ∧ total ≤ 36*μ^2 := by
  intro total
  have hQ₀ := zero_lt_one.trans_le hQ
  have hf : 1 ≤ freq := (one_le_pow₀ hQ).trans_eq scale
  have hf₀ := zero_lt_one.trans_le hf
  have lower : (freq^2)⁻¹ ≤ freq⁻¹ := inv_anti₀ hf₀ (le_self_pow₀ hf (by decide : (2:ℕ) ≠ 0))
  have tail := mul_le_mul_of_nonneg_left (add_le_add_left lower freq⁻¹) hQ₀.le
  have loss : (16*Q+18)*err ≤ (34*Q)*freq⁻¹ :=
    mul_le_mul (by linarith only [hQ]) accurate non (by positivity)
  have combined : total ≤ 36*(Q*freq⁻¹) := by dsimp only [total]; linarith only [tail,loss]
  have identity : Q*freq⁻¹ = (Q⁻¹)^3 := by rw [← scale]; field_simp [hQ₀.ne']
  have invQ : Q⁻¹ ≤ μ := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hμ) mach
  have square : Q*freq⁻¹ ≤ μ^2 := by
    rw [identity]
    exact (pow_le_pow_of_le_one (inv_nonneg.mpr hQ₀.le) (inv_le_one_of_one_le₀ hQ) (by decide : 2 ≤ 3)).trans
      (pow_le_pow_left₀ (inv_nonneg.mpr hQ₀.le) invQ 2)
  exact ⟨combined,combined.trans (mul_le_mul_of_nonneg_left square (by norm_num))⟩

/-- The full enthalpy Hessian of this Newton output on its positive parent.
The two-jet of the same finite sound field and the measured parent gradient
enter before any replacement by the scheduled costs. -/
theorem ClosedSeedNewtonSolution.positive_packet_physical_hessian_increment
    {T μ z R Dq : ℝ} {q N : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R ((outerLayerFrequency z 1)^(-(N:ℝ)+Dq)) q)
    (parent : Flow) (G : ℝ) (hG : 0 ≤ G) (hμ : 0 < μ) (hz : 10 ≤ z) (hq : 2 ≤ q) (order : Dq+(q:ℝ)+20 ≤ N)
    (smooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space))) :
    let freq := outerLayerFrequency z 1
    let Q := Real.exp (Real.log freq/4)
    let A := 64*Real.exp 6
    let M := 2*μ^2*outerShearSize z 2*(G*outerShearSize z 1)
    4 ≤ Q → Q^4 = freq → μ⁻¹ ≤ Q →
    (∀ (t : Icc (0:ℝ) T) x,
      let sound (y : Space) := (Z (t,y)).snd
      let old (y : Space) := (parent.ρ t y)⁻¹
      let H (c : Space → ℝ) := fderiv ℝ (gradient (fun y => (1-(c y)^2)/2)) x
      |sound x| ≤ Q ∧ ‖gradient sound x‖ ≤ Q ∧ ‖fderiv ℝ (gradient sound) x‖ ≤ Q ∧
      ∃ fast rem : Space →L[ℝ] Space, H sound-H old = fast+rem ∧
        ‖rem‖ ≤ Q*(freq⁻¹+(freq^2)⁻¹) ∧ ‖fast‖ ≤ M*(A+1) ∧
        ∀ e : Space, ⟪fast e,e⟫_ℝ ≤ (M*(Real.exp (-8*z^2)*A+Real.exp (-(z^4)/32)))*‖e‖^2) →
    PhysicalPacketHessianIncrement T (μ^2*(outerPacketHessianCostForGradient G*outerShearSize z 1*outerShearSize z 2))
      (μ^2*outerPacketSignedHessianCostForGradient G μ z 1) parent correction.flow := by
  intro freq Q A M four scale mach finite
  let err := freq^(-(N:ℝ)+Dq)
  let tail := Q*(freq⁻¹+(freq^2)⁻¹)
  let loss := (16*Q+18)*err
  let lead := M*(Real.exp (-8*z^2)*A+Real.exp (-(z^4)/32))
  let C := 2*G*(A+1)
  have hz₀ := (by norm_num : (0:ℝ) ≤ 10).trans hz
  have two := (by norm_num : (2:ℝ) ≤ 4).trans four
  have oneQ := one_le_two.trans two
  have hf : 1 ≤ freq := (one_le_pow₀ oneQ).trans_eq scale
  obtain ⟨errPos,errSmall,_⟩ := packet_newton_hessian_accuracy_of_retained_order two scale order
  have errFreq : err ≤ freq⁻¹ := (Real.rpow_le_rpow_of_exponent_le hf
      (by linarith only [order, Nat.cast_nonneg (α := ℝ) q] : -(N:ℝ)+Dq ≤ -1)).trans_eq (Real.rpow_neg_one freq)
  obtain ⟨tailAtFreq,tailAtMach⟩ := quarter_frequency_hessian_tails oneQ scale hμ mach errPos errFreq
  have hf₀ : 0 < freq := Real.exp_pos _
  have logF : Real.log freq = z^3 := log_second_packet_frequency_eq hz₀
  have unitCost : Q*freq⁻¹ ≤ Real.exp (-z^2) := by
    change Real.exp (Real.log freq/4)*freq⁻¹ ≤ _
    calc
      _ = Real.exp (Real.log freq/4-Real.log freq) := by rw [Real.exp_sub,Real.exp_log hf₀]; exact (div_eq_mul_inv _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [logF]; nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z),sq_nonneg z])
  have A₀ : 0 ≤ A := by unfold A; positivity
  have C₀ : 0 ≤ C := by unfold C; positivity
  have leading : lead ≤ μ^2*C*Real.exp (-z^2) := calc
    _ = (μ^2*(2*G))*(Real.exp (z^2)*Real.exp z*(Real.exp (-8*z^2)*A+Real.exp (-(z^4)/32))) := by
      dsimp only [lead,M,outerShearSize,outerFastScale]; ring
    _ ≤ (μ^2*(2*G))*((A+1)*Real.exp (-z^2)) :=
      mul_le_mul_of_nonneg_left (second_packet_leading_hessian_decay hz) (by positivity)
    _ = _ := by dsimp only [C]; ring
  have signedPaid : lead+(tail+loss) ≤ μ^2*outerPacketSignedHessianCostForGradient G μ z 1 := calc
    _ ≤ μ^2*C*Real.exp (-z^2)+36*Real.exp (-z^2) :=
      add_le_add leading (tailAtFreq.trans (mul_le_mul_of_nonneg_left unitCost (by norm_num)))
    _ = (μ^2*C+36)*Real.exp (-z^2) := (add_mul _ _ _).symm
    _ ≤ ((μ^2+1)*(C+36))*Real.exp (-z^2) := mul_le_mul_of_nonneg_right
      (by nlinarith only [C₀,sq_nonneg μ]) (Real.exp_nonneg _)
    _ = _ := by
      change _ = μ^2*((C+36)*(1+μ⁻¹^2)*Real.exp (-z^2))
      field_simp [hμ.ne']
  have shear : 1 ≤ outerShearSize z 1*outerShearSize z 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hz₀) (Real.one_le_exp (sq_nonneg z))
  have absPaid : M*(A+1)+(tail+loss) ≤ μ^2*(outerPacketHessianCostForGradient G*outerShearSize z 1*outerShearSize z 2) := calc
    _ ≤ M*(A+1)+(36*μ^2)*(outerShearSize z 1*outerShearSize z 2) :=
      add_le_add le_rfl (tailAtMach.trans (le_mul_of_one_le_right (by positivity) shear))
    _ = _ := by dsimp only [M,A,outerPacketHessianCostForGradient]; ring
  intro t x
  let H (c : Space → ℝ) := fderiv ℝ (gradient (fun y => (1-(c y)^2)/2)) x
  let Hnew := H (fun y => (correction.flow.ρ t y)⁻¹)
  let Hprepared := H (fun y => (Z (t,y)).snd)
  let Hold := H (fun y => (parent.ρ t y)⁻¹)
  obtain ⟨zero,one,twoJets,fast,rem,split,remainder,absolute,signed⟩ := finite t x
  have delta : ‖Hnew-Hprepared‖ ≤ loss :=
    (correction.enthalpy_hessian_of_actual_sound_error hq (by norm_num) (Real.exp_nonneg _)
      errPos errSmall smooth t x zero one twoJets).1
  have equation : Hnew-Hold = fast+(rem+(Hnew-Hprepared)) := by
    change Hprepared-Hold = fast+rem at split
    rw [← add_assoc,← split]
    abel
  have low := (norm_add_le rem (Hnew-Hprepared)).trans (add_le_add remainder delta)
  change ‖Hnew-Hold‖ ≤ _ ∧ ∀ e : Space, ⟪(Hnew-Hold) e,e⟫_ℝ ≤ _
  rw [equation]
  refine ⟨((norm_add_le _ _).trans (add_le_add absolute low)).trans absPaid,?_⟩
  intro e
  have quadratic : ⟪(rem+(Hnew-Hprepared)) e,e⟫_ℝ ≤ (tail+loss)*‖e‖^2 :=
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((rem+(Hnew-Hprepared)).le_of_opNorm_le low e) (norm_nonneg _))).trans_eq (by ring)
  rw [add_apply,inner_add_left]
  apply (add_le_add (signed e) quadratic).trans
  exact (add_mul lead (tail+loss) (‖e‖^2)).symm.le.trans (mul_le_mul_of_nonneg_right signedPaid (sq_nonneg _))

/-- The retained second spatial order is used on the Newton correction.
The phase sum, signed leading Hessian and corrected density live on
the same closed interval. -/
theorem ClosedSeedNewtonSolution.second_packet_physical_hessian_increment
    {T μ z R Dq : ℝ} {q N : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T (5/4) R ((outerLayerFrequency z 1)^(-(N:ℝ)+Dq)) q)
    (parent : Flow) (hμ : 0 < μ) (hz : 10 ≤ z) (hq : 2 ≤ q) (order : Dq+(q:ℝ)+20 ≤ N)
    (smooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space))) :
    let freq := outerLayerFrequency z 1
    let Q := Real.exp (Real.log freq/4)
    let A := 64*Real.exp 6
    let M := 2*μ^2*outerShearSize z 2*((A+3)*outerShearSize z 1)
    4 ≤ Q → Q^4 = freq → μ⁻¹ ≤ Q →
    (∀ (t : Icc (0:ℝ) T) x,
      let sound (y : Space) := (Z (t,y)).snd
      let old (y : Space) := (parent.ρ t y)⁻¹
      let H (c : Space → ℝ) := fderiv ℝ (gradient (fun y => (1-(c y)^2)/2)) x
      |sound x| ≤ Q ∧ ‖gradient sound x‖ ≤ Q ∧ ‖fderiv ℝ (gradient sound) x‖ ≤ Q ∧
      ∃ fast rem : Space →L[ℝ] Space, H sound-H old = fast+rem ∧
        ‖rem‖ ≤ Q*(freq⁻¹+(freq^2)⁻¹) ∧ ‖fast‖ ≤ M*(A+1) ∧
        ∀ e : Space, ⟪fast e,e⟫_ℝ ≤ (M*(Real.exp (-8*z^2)*A+Real.exp (-(z^4)/32)))*‖e‖^2) →
    PhysicalPacketHessianIncrement T (μ^2*(outerPacketHessianCost*outerShearSize z 1*outerShearSize z 2))
      (μ^2*outerPacketSignedHessianCost μ z 1) parent correction.flow :=
  correction.positive_packet_physical_hessian_increment parent (64*Real.exp 6+3)
    (by positivity) hμ hz hq order smooth

/-- The second correction as a pressure background for the third packet.
The history horizon is its whole construction interval. The positive
part is paid on the original slow seed clock. -/
structure SecondPacketSeedClockCurvature {μ z : ℝ} (seedTime CH : ℝ)
    (first : ExactOuterLayer μ z 1) (next : ExactOuterLayer μ z 2) : Prop where
  increment : PhysicalPacketHessianIncrement first.nextPacketStop
    (μ^2*(outerPacketHessianCost*outerShearSize z 1*outerShearSize z 2))
    (μ^2*outerPacketSignedHessianCost μ z 1) first.flow next.flow
  history : SlowPacketHistoryCurvature μ (μ*first.nextPacketStop) seedTime
    ((CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2) 1 next.flow
  /-- Cost before rounding to one, on the same original seed clock. -/
  history_at_charge : SlowPacketHistoryCurvature μ (μ*first.nextPacketStop) seedTime
    ((CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2)
    (1/2+seedTime^2*outerPacketSignedHessianCost μ z 1) next.flow

theorem SecondPacketSeedClockCurvature.of_increment
    {μ z S seedTime CH ζ : ℝ} {first : ExactOuterLayer μ z 1} {next : ExactOuterLayer μ z 2}
    (old : SlowPacketHistoryCurvature μ S seedTime (CH*outerShearSize z 0*outerShearSize z 1) (1/2) first.flow)
    (inc : PhysicalPacketHessianIncrement first.nextPacketStop
      (μ^2*(outerPacketHessianCost*outerShearSize z 1*outerShearSize z 2))
      (μ^2*outerPacketSignedHessianCost μ z 1) first.flow next.flow)
    (hμ : 0 < μ) (window : μ*first.nextPacketStop ≤ S) (seed : seedTime ∈ Icc 0 1)
    (hCH : 0 ≤ CH) (scales : FirstChildActivationScales z ζ)
    (reserve : outerPacketSignedHessianCost μ z 1 ≤ 1/2) :
    SecondPacketSeedClockCurvature seedTime CH first next := by
  have non := outerPacketSignedHessianCost_nonneg μ z 1
  have square : seedTime^2 ≤ 1 := (pow_le_pow_left₀ seed.1 seed.2 2).trans_eq (one_pow 2)
  have paid := (mul_le_of_le_one_left non square).trans reserve
  have one := zero_le_one.trans scales.2.1
  have two := one.trans scales.2.2.1
  have hz : 1 ≤ z := (by norm_num : (1:ℝ) ≤ 3).trans scales.1
  have grows : outerShearSize z 1 ≤ outerShearSize z 2 :=
    Real.exp_le_exp.mpr (le_self_pow₀ hz (by decide : (2:ℕ) ≠ 0))
  have price := mul_le_mul (mul_le_mul_of_nonneg_left scales.2.2.1 hCH) grows two (mul_nonneg hCH two)
  have measured := old.add_physical_increment inc hμ window non
  have absolute : CH*outerShearSize z 0*outerShearSize z 1+outerPacketHessianCost*outerShearSize z 1*outerShearSize z 2 ≤
      (CH+outerPacketHessianCost)*outerShearSize z 1*outerShearSize z 2 := calc
    _ ≤ CH*outerShearSize z 1*outerShearSize z 2+outerPacketHessianCost*outerShearSize z 1*outerShearSize z 2 :=
      add_le_add price le_rfl
    _ = _ := by ring
  have sharp := measured.mono_bounds absolute le_rfl
  exact ⟨inc,sharp.mono_bounds le_rfl (by linarith only [paid]),sharp⟩

end ChaplyginBlowup.Seed
