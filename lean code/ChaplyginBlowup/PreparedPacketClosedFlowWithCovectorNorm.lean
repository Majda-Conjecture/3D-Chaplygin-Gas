import ChaplyginBlowup.PreparedPacketClosedFlowFromDistortion
import ChaplyginBlowup.PreparedPacketPhysicalFlowFromProfileJets

/-! The lifted profile flow can be used for the actual approximate velocity
because its ODE reads the same finite sum as the packet graph. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic
open Seed

set_option maxHeartbeats 6000000 in
theorem exists_preparedPacket_closedFlow_of_profile_jets_with_covector_norm {T freq : ℝ}
    (hT : 0 < T) (hf : 1 ≤ freq) {N : ℕ} (hN : 2 ≤ N) (V : ℕ → SoundProfile)
    (l : Space →L[ℝ] ℝ)
    (v₀ v : SpaceTime → Space) (φ : SpaceTime → ℝ) (Φ₀ : ℝ → Space ≃ₜ Space)
    (J Q C₁ C₃ M L H : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ₀ z.1 z.2
    let C (j : ℕ) := if j ≤ 2 then C₁ else C₃
    let D := Q+J*max 1 J
    let rate := max 1 ‖l‖*(2*freq⁻¹*((D*C₁:ℝ≥0):ℝ)+
      ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*((D*C₃:ℝ≥0):ℝ))
    let K := max 1 (J*Real.toNNReal (1+(freq*max 1 ‖l‖)*(rate*T)*Real.exp 1))
    ContinuousOn v₀ S →
    ClosedSlabFlowRegularity T X v₀ →
    (∀ x, Φ₀ 0 x = x) →
    (∀ t ∈ I, Differentiable ℝ (Φ₀ t : Space → Space)) →
    (∀ t ∈ I, ∀ y, φ (t,X (t,y)) = l y) →
    (∀ t ∈ I, LipschitzWith J (Φ₀ t : Space → Space) ∧
      LipschitzWith J ((Φ₀ t).symm : Space → Space)) →
    (∀ t ∈ I, ∀ x, ‖inverseFlowJacobian X (t,x)‖ ≤ J) →
    (∀ t ∈ I, LipschitzWith Q (fun x => inverseFlowJacobian X (t,x))) →
    (∀ t ∈ I, ∀ q, l (seedPulledProfileVelocity X V 1 t q) = 0) →
    (∀ j ∈ Finset.Icc 1 N,
      ContDiffOn ℝ 1 (V j) (S ×ˢ (univ : Set ℝ)) ∧
      ∀ z ∈ S ×ˢ (univ : Set ℝ), ‖V j z‖ ≤ C j ∧
        ‖fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) z‖ ≤ C j) →
    rate*T ≤ 1 →
    EqOn v (fun z => v₀ z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • (V j (phaseGraph freq φ z)).fst) S →
    ContDiff ℝ 2 v →
    ClosedBackgroundSobolevPath hT v 0 →
    (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ M ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    (∀ t ∈ I, LipschitzWith H (fun x => velocityJacobian v (t,x))) →
    Nonempty (PreparedPacketClosedFlow T v K (T*(H:ℝ)*(K:ℝ)^4)) := by
  intro I S X C D rate K cv₀ base start diff phase lip invBound invLip head profiles
    small vEq hv Pv caps grad
  obtain ⟨Ψ,init,ode,distortion⟩ := exists_physical_packetFlow_from_closed_profile_jets
    hT hf hN V l v₀ φ Φ₀ J Q C₁ C₃ cv₀ base start diff phase lip invBound invLip head profiles
  have ode' (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun s => Ψ s x) (v (t,Ψ t x)) I t := by
    rw [vEq ⟨ht,mem_univ _⟩]
    exact ode t ht x
  have hfreq : 0 < freq := zero_lt_one.trans_le hf
  have hl : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have ha : 0 ≤ freq*max 1 ‖l‖ := by positivity
  have angle : max 1 ‖freq • l‖ ≤ freq*max 1 ‖l‖ := by
    apply max_le (one_le_mul_of_one_le_of_one_le hf hl)
    rw [norm_smul,Real.norm_of_nonneg hfreq.le]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hfreq.le
  have rate0 : 0 ≤ rate := by dsimp only [rate]; positivity
  have lip' (t : ℝ) (ht : t ∈ I) :
      LipschitzWith K (Ψ t : Space → Space) ∧ LipschitzWith K ((Ψ t).symm : Space → Space) := by
    have time := mul_le_mul_of_nonneg_left ht.2 rate0
    have initial0 := mul_nonneg rate0 ht.1
    have cost : max 1 ‖freq • l‖*(rate*t)*Real.exp (rate*t) ≤ (freq*max 1 ‖l‖)*(rate*T)*Real.exp 1 :=
      mul_le_mul (mul_le_mul angle time initial0 ha)
        (Real.exp_le_exp.mpr (time.trans small)) (Real.exp_nonneg _) (by positivity)
    have leK : J*Real.toNNReal (1+max 1 ‖freq • l‖*(rate*t)*Real.exp (rate*t)) ≤ K :=
      (mul_le_mul_of_nonneg_left (Real.toNNReal_mono (add_le_add le_rfl cost))
        J.coe_nonneg).trans (le_max_right _ _)
    exact ⟨(distortion t ht).1.weaken leK,(distortion t ht).2.weaken leK⟩
  obtain ⟨flow,_⟩ := exists_preparedPacket_closedFlow_of_distortion hT v Ψ M L K H
    hv Pv caps grad init ode' lip'
  exact ⟨flow⟩

end ChaplyginBlowup.Acoustic
