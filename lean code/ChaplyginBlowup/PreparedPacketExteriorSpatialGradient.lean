import ChaplyginBlowup.SoundProfileMeanFirstOrderSum
import ChaplyginBlowup.SoundProfilePhaseGraphOutsideSpacetime
import ChaplyginBlowup.RadialPowerEnvelope

/-! The actual finite packet has only its mean gradient outside the
transported support. Use the original mean weight on the closed window. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 18000000 in
/-- The two physical spatial gradients of the approximate increment
gain the two inverse powers of frequency outside the transported packet,
including at the left and right time faces. -/
theorem ClosedSoundProfilePrefix.spatialGradient_outside_packet :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R ℓ L freq : ℝ} {N : ℕ} (hN : 2 ≤ N)
      {X normal vOld : SpaceTime → Space} {K : Set Space} {cOld φ : SpaceTime → ℝ}
      {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
      (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (vOld z,cOld z)) φ amp lead)
      (hT : 0 < T) (ha : 0 ≤ a) (ha' : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
      (hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖)
      (cA : SpaceTime → ℝ) (vA : SpaceTime → Space),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let Z (z : SpaceTime) : SoundState := (vOld z,cOld z)+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
      let H := C₀*(∑ i ∈ Finset.Icc 2 N, (P.meanCap i 0+P.meanCap i 1))*weight 3 P.A P.r
      EqOn (fun z => (vA z,cA z)) Z S →
      ∀ (t : Icc (0:ℝ) T) x, (ℓ/2)*L < ‖x‖ →
        ‖fderiv ℝ (fun y => cA (t,y)-cOld (t,y)) x‖+
          ‖fderiv ℝ (fun y => vA (t,y)-vOld (t,y)) x‖ ≤
          (2*H)*(freq^2)⁻¹*radialPowerEnvelope a R ‖x‖ := by
  obtain ⟨C₀,hC₀,mean⟩ := ClosedSoundProfilePrefix.meanSum_firstOrder_weightedJets
  refine ⟨C₀,hC₀,?_⟩
  intro T a R ℓ L freq N hN X normal vOld K cOld φ amp lead P hT ha ha' hR hf Y hL hK hXY hX cA vA
    S Z H hApprox t x hx
  let z : SpaceTime := (t,x)
  let M (w : SpaceTime) := ∑ i ∈ Finset.Icc 2 N, (freq⁻¹)^i • P.mean i w
  obtain ⟨hM,hJets⟩ := mean P hT ha' hR hf
  have hz : z ∈ S := ⟨t.property,mem_univ x⟩
  have hPhase := P.phaseGraph_eventuallyEq_mean_outside_packetWithin (freq := freq) Y hL hK hXY hX z hx
  have hSum : (fun w : SpaceTime => (vOld w,cOld w)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • P.mean i w) =
      (fun w : SpaceTime => (vOld w,cOld w)+M w) := by
    have hSet : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    funext w
    dsimp only [M]
    rw [hSet,Finset.sum_insert (by simp [Finset.mem_Icc]),P.mean_first_zero,Pi.zero_apply,smul_zero,zero_add]
  rw [hSum] at hPhase
  let emb (y : Space) : SpaceTime := (t,y)
  have hMember (y : Space) : emb y ∈ S := ⟨t.property,mem_univ y⟩
  have hEmb : HasFDerivAt emb (inr ℝ ℝ Space) x := hasFDerivAt_prodMk_right (t:ℝ) x
  have hInto : Tendsto emb (𝓝 x) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hEmb.continuousAt,Eventually.of_forall hMember⟩
  have hPair : (fun y => (vA (t,y)-vOld (t,y),cA (t,y)-cOld (t,y))) =ᶠ[𝓝 x] (M ∘ emb) := by
    filter_upwards [hPhase.comp_tendsto hInto] with y hy
    have hState := (hApprox (hMember y)).trans hy
    apply Prod.ext
    · change vA (emb y)-vOld (emb y) = (M (emb y)).fst
      rw [show vA (emb y) = vOld (emb y)+(M (emb y)).fst from congrArg Prod.fst hState]
      abel
    · change cA (emb y)-cOld (emb y) = (M (emb y)).snd
      rw [show cA (emb y) = cOld (emb y)+(M (emb y)).snd from congrArg Prod.snd hState]
      abel
  let D := fderivWithin ℝ M S z
  have hMd : HasFDerivWithinAt M D S z := ((hM.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hSpatial := hMd.comp_hasFDerivAt x hEmb (Eventually.of_forall hMember)
  have hCeq : fderiv ℝ (fun y => cA (t,y)-cOld (t,y)) x = fderiv ℝ ((snd ℝ Space ℝ) ∘ M ∘ emb) x :=
    (hPair.fun_comp Prod.snd).fderiv_eq
  have hVeq : fderiv ℝ (fun y => vA (t,y)-vOld (t,y)) x = fderiv ℝ ((fst ℝ Space ℝ) ∘ M ∘ emb) x :=
    (hPair.fun_comp Prod.fst).fderiv_eq
  rw [hCeq,hVeq,((snd ℝ Space ℝ).hasFDerivAt.comp x hSpatial).fderiv,
    ((fst ℝ Space ℝ).hasFDerivAt.comp x hSpatial).fderiv]
  have hDcap : ‖D.comp (inr ℝ ℝ Space)‖ ≤ ‖D‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ ℝ Space))
  have hCcap : ‖(snd ℝ Space ℝ).comp (D.comp (inr ℝ ℝ Space))‖ ≤ ‖D‖ :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_snd_le _ _ _)).trans hDcap)
  have hVcap : ‖(fst ℝ Space ℝ).comp (D.comp (inr ℝ ℝ Space))‖ ≤ ‖D‖ :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_fst_le _ _ _)).trans hDcap)
  let w := conjugatingWeight a R x
  have hw : 0 < w := conjugatingWeight_pos a R x
  have hW : w*‖D‖ ≤ H*(freq^2)⁻¹ := (hJets t x).2
  have hNonneg : 0 ≤ H*(freq^2)⁻¹ := (mul_nonneg hw.le (norm_nonneg _)).trans hW
  have hUnweight : ‖D‖ ≤ (H*(freq^2)⁻¹)*radialPowerEnvelope a R ‖x‖ := by
    have h : ‖D‖ ≤ (H*(freq^2)⁻¹)/w :=
      (le_div_iff₀ hw).mpr ((mul_comm ‖D‖ w).le.trans hW)
    rw [div_eq_mul_inv] at h
    exact h.trans (mul_le_mul_of_nonneg_left (inverse_conjugatingWeight_le_radialPowerEnvelope ha
      (zero_lt_one.trans_le hR) x) hNonneg)
  exact (add_le_add (hCcap.trans hUnweight) (hVcap.trans hUnweight)).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
