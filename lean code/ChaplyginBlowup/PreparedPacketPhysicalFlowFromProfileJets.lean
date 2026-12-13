import ChaplyginBlowup.OuterSeedPhysicalFlowFromLift
import ChaplyginBlowup.PreparedPacketLiftedVelocityScale
import ChaplyginBlowup.OuterSeedProfileFirstJetLipschitz

/-! The original first jets of the finite profiles supply the extended
velocity constant after pulling back by the same base flow. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 6000000 in
theorem exists_physical_packetFlow_from_closed_profile_jets {T freq : ℝ} (hT : 0 < T)
    (hf : 1 ≤ freq) {N : ℕ} (hN : 2 ≤ N) (V : ℕ → SoundProfile)
    (l : Space →L[ℝ] ℝ)
    (v : SpaceTime → Space) (φ : SpaceTime → ℝ) (ΦB : ℝ → Space ≃ₜ Space)
    (J Q C₁ C₃ : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let X (z : SpaceTime) := ΦB z.1 z.2
    let C (j : ℕ) := if j ≤ 2 then C₁ else C₃
    let D := Q+J*max 1 J
    let rate := max 1 ‖l‖*(2*freq⁻¹*((D*C₁:ℝ≥0):ℝ)+
      ((Finset.Icc 3 N).card:ℝ)*(freq⁻¹)^2*((D*C₃:ℝ≥0):ℝ))
    let U (z : SpaceTime) :=
      v z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • (V j (phaseGraph freq φ z)).fst
    ContinuousOn v S →
    ClosedSlabFlowRegularity T X v →
    (∀ x, X (0,x) = x) →
    (∀ t ∈ I, Differentiable ℝ (ΦB t : Space → Space)) →
    (∀ t ∈ I, ∀ y, φ (t,X (t,y)) = l y) →
    (∀ t ∈ I, LipschitzWith J (ΦB t : Space → Space) ∧
      LipschitzWith J ((ΦB t).symm : Space → Space)) →
    (∀ t ∈ I, ∀ x, ‖inverseFlowJacobian X (t,x)‖ ≤ J) →
    (∀ t ∈ I, LipschitzWith Q (fun x => inverseFlowJacobian X (t,x))) →
    (∀ t ∈ I, ∀ q, l (seedPulledProfileVelocity X V 1 t q) = 0) →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ 1 (V j) Ω ∧
      ∀ e ∈ Ω, ‖V j e‖ ≤ C j ∧ ‖fderivWithin ℝ (V j) Ω e‖ ≤ C j) →
    ∃ Ψ : ℝ → Space ≃ₜ Space,
      (∀ x, Ψ 0 x = x) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => Ψ s x) (U (t,Ψ t x)) I t) ∧
      ∀ t ∈ I,
        let K := J*Real.toNNReal (1+max 1 ‖freq • l‖*(rate*t)*Real.exp (rate*t))
        LipschitzWith K (Ψ t : Space → Space) ∧ LipschitzWith K ((Ψ t).symm : Space → Space) := by
  intro I S Ω X C D rate U hv flow start deriv phase baseLip baseNorm baseDiff head profiles
  let E := I ×ˢ (univ : Set (Space × ℝ))
  let A (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  let F (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,X (A z)),z.2.2)
  let B (t : ℝ) (q : Space × ℝ) :=
    ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • seedPulledProfileVelocity X V j t q
  have mapA : MapsTo A E S := fun z hz => ⟨hz.1,mem_univ _⟩
  have cA : Continuous A := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cF : ContinuousOn F E := (continuous_fst.continuousOn.prodMk
    (flow.continuous_position.comp cA.continuousOn mapA)).prodMk
      (continuous_snd.comp continuous_snd).continuousOn
  have cJ := flow.continuous_inverse.comp cA.continuousOn mapA
  have contB : ContinuousOn (Function.uncurry B) E := by
    apply continuousOn_finsetSum
    intro j hj
    change ContinuousOn (fun z => (freq⁻¹)^j • seedPulledProfileVelocity X V j z.1 z.2) E
    have hMap : MapsTo F E Ω := fun z hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
    exact (cJ.clm_apply (((profiles j hj).1.continuousOn.comp cF hMap).fst)).const_smul ((freq⁻¹)^j)
  have pulled (t : ℝ) (ht : t ∈ I) (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      LipschitzWith (D*C j) (seedPulledProfileVelocity X V j t) := by
    have jet := profiles j hj
    have value (q : Space × ℝ) : ‖(V j ((t,q.1),q.2)).fst‖ ≤ C j :=
      (_root_.norm_fst_le _).trans (jet.2 _ ⟨⟨ht,mem_univ _⟩,mem_univ _⟩).1
    have hlip : LipschitzWith (C j) (fun p : Space × ℝ => (V j ((t,p.1),p.2)).fst) :=
      seed_profileVelocity_lipschitz_of_closed_firstJet (T := T) (M := C j) (V j) ht
      (jet.1.differentiableOn (by simp)) (fun e he => (jet.2 e he).2)
    have output := seedPulledProfileVelocity_lipschitz (X := X) (V := V) (t := t) (j := j)
      (Kx := J) (K := J) (L := Q) (M := C j) (H := C j) (baseLip t ht).1
      (baseNorm t ht) (baseDiff t ht) value hlip
    rwa [show Q*C j+J*C j*max 1 J = D*C j from by dsimp only [D]; ring] at output
  have hLip (t : ℝ) (ht : t ∈ I) :
      LipschitzWith (Real.toNNReal rate) (fun q => (B t q,(freq • l) (B t q))) := by
    apply preparedPacket_liftedVelocity_lipschitz_from_head_tail hf l
      (fun j => seedPulledProfileVelocity X V j t) hN (D*C₁) (D*C₃) (head t ht)
    · intro j hj
      have range := Finset.mem_Icc.mp hj
      simpa only [C,if_pos range.2] using pulled t ht j (Finset.mem_Icc.mpr ⟨range.1,range.2.trans hN⟩)
    · intro j hj
      have range := Finset.mem_Icc.mp hj
      simpa only [C,if_neg (by omega : ¬j ≤ 2)] using
        pulled t ht j (Finset.mem_Icc.mpr ⟨by omega,range.2⟩)
  have non : 0 ≤ rate := by dsimp only [rate]; positivity
  obtain ⟨Ψ,init,ode,distortion⟩ := exists_physical_seedFlow_from_lift
    (K := Real.toNNReal rate) (Kbase := J) hT N V l v φ ΦB
    hv flow start deriv phase baseLip contB hLip
  exact ⟨Ψ,init,ode,fun t ht => by simpa only [Real.coe_toNNReal _ non] using distortion t ht⟩

end ChaplyginBlowup.Seed
