import ChaplyginBlowup.OuterSeedPhysicalFlowAtScale
import ChaplyginBlowup.OuterSeedNewtonBaseRepresentatives
import ChaplyginBlowup.OuterSeedLowPhysicalCapsFromGraph
import ChaplyginBlowup.OuterClosedFlowFromDistortion

/-! The same physical phase sum supplies the distortion bound and all
Newton flow traces. The second flow derivative uses the weighted graph
of that same approximate state. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff NNReal ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxHeartbeats 8500000 in
theorem PreparedFiniteSeedHistory.newton_flow_geometry_of_actual_graph
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ J D : ℝ≥0, 1 ≤ J ∧ 1 ≤ D ∧
    ∀ {X τ μ freq a radius : ℝ}, 2 ≤ X → (hτ : 0 < τ) → τ ≤ 6 →
    (hμ : 0 < μ) → μ ≤ 1 → (hf : 1 ≤ freq) → 0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ radius →
    ∀ {N bProfile q qHead b : ℕ}, 2 ≤ N → 1 ≤ bProfile → 6 ≤ b →
    ((Finset.Icc 3 N).card:ℝ)*X^(q*2+3) ≤ freq →
    6*(D:ℝ)*(2*X^qHead+1) ≤ freq →
    ∀ {w : Flow} {φ : SpaceTime → ℝ} {m amp : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m amp P₂ V K →
    (∀ j, 1 ≤ j → j ≤ N → CompletedProfileMixedGrades (τ/μ) X μ bProfile q (V j)) →
    let T := τ/μ
    let hT := div_pos hτ hμ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    (∀ j ∈ Finset.Icc 1 2, ∀ z ∈ Ω, ‖V j z‖ ≤ μ*X^qHead ∧
      ‖fderivWithin ℝ (V j) Ω z‖ ≤ μ*X^qHead) →
    let p := zero_lt_one.trans_le hf
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    ∀ base : ScaledSoundCorrectionSpace hT.le p b,
    (∀ n, ∃ upper : ScaledSoundCorrectionSpace hT.le p (b+n),
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n) upper = base) →
    (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a radius x • (soundFibreEquiv (U (t,x))-soundRest)) →
    ∀ G : SpaceTime → SoundState, ContDiff ℝ 2 G → EqOn G U S →
    let v (z : SpaceTime) := (G z).fst
    let H := exists_scaledSoundTrial_commonPhysicalCaps.choose*(freq^6*‖base‖)
    let Kflow := J*Real.toNNReal (1+6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1)
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let Y (z : SpaceTime) := Φ z.1 z.2
      ClosedSlabFlowRegularity T Y v ∧ (∀ x, Y (0,x) = x) ∧
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space)) ∧
      (∀ t : I, ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) ∧
      (∀ t : I, eLpNorm (fderiv ℝ (Φ t : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal Kflow) ∧
      (∀ t : I, eLpNorm (fderiv ℝ ((Φ t).symm : Space → Space)) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal Kflow) ∧
      (∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => Y (z.1,x)) z.2) S) ∧
      (∀ n, HasContinuousBoundedSpatialDerivativesTo n (fun (t : I) x => Y (t,x)-x)) ∧
      (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (fun y => Y (t,y)) x‖ ≤ T*H*(Kflow:ℝ)^4) ∧
      (Kflow:ℝ) ≤ (J:ℝ)*(1+Real.exp 1)*freq := by
  let entry := @PreparedFiniteSeedHistory.physical_flow_distortion_at_scale speed A Q At Qt B R P r M Mt hr hM hMt
  let J := entry.choose
  let D := entry.choose_spec.choose
  have limits := entry.choose_spec.choose_spec
  refine ⟨J,D,limits.1,limits.2.1,?_⟩
  intro X τ μ freq a radius hx hτ short hμ hu hf ha ha' hR N bProfile q qHead b hN hBp hb tail head
    w φ m amp P₂ V K data grades T hT I S Ω W U headJets p Z base lifts hTrace G sG agree v H Kflow
  obtain ⟨Φ,start,ode,lip⟩ := @limits.2.2 X τ μ freq hx hτ short hμ hu hf N bProfile q qHead
    hN hBp tail head w φ m amp P₂ V K data grades headJets
  obtain ⟨compact,smooth,off,_⟩ := data.closed_weighted_finite_fields (freq := freq) hτ hμ p a radius
  have vSmooth : ContDiffOn ℝ ∞ v S :=
    smooth.fst.congr (fun z hz => congrArg Prod.fst (agree hz))
  have cSmooth : ContDiffOn ℝ ∞ (fun z => (G z).snd) S :=
    smooth.snd.congr (fun z hz => congrArg Prod.snd (agree hz))
  have spatial (t : I) : ContDiff ℝ ∞ (fun x => soundPerturbation v (fun z => (G z).snd) (t,x)) := by
    have hv : ContDiff ℝ ∞ (fun x => v (t,x)) := contDiffOn_univ.mp
      (vSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
    have hc : ContDiff ℝ ∞ (fun x => (G (t,x)).snd) := contDiffOn_univ.mp
      (cSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
    exact energyPairMap.contDiff.comp ((hc.sub contDiff_const).prodMk hv)
  have trace := weighted_newton_trace_of_closed_sound_agreement U G agree (Z base) hTrace
  obtain ⟨caps,hLip⟩ := seed_low_physical_caps_of_weighted_graph hT hf ha ha' hR hb base lifts
    (fun z => (G z).snd) v sG.snd sG.fst spatial trace
  have rate (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun s => Φ s x) (v (t,Φ t x)) I t := by
    have read := congrArg Prod.fst (agree (show (t,Φ t x) ∈ S from ⟨ht,mem_univ _⟩))
    simp only [U,W,Prod.fst_add,Prod.fst_sum,Prod.smul_fst] at read
    exact (ode t ht x).congr_deriv read.symm
  have H₀ : 0 ≤ H := mul_nonneg exists_scaledSoundTrial_commonPhysicalCaps.choose_spec.1.le (by positivity)
  let V₀ := Real.toNNReal H
  have geo := @exists_closed_flow_geometry_from_distortion T hT (K ∪ Metric.closedBall (0:Space) (2+T))
    compact v Φ V₀ V₀ Kflow V₀ vSmooth
    (fun t ht x hx => (congrArg Prod.fst (agree (show (t,x) ∈ S from ⟨ht,mem_univ _⟩))).trans
      (congrArg Prod.fst (off t ht x hx)))
    (fun t ht x => by rw [Real.coe_toNNReal _ H₀]; exact ⟨(caps ⟨t,ht⟩ x).1,(caps ⟨t,ht⟩ x).2.1⟩)
    hLip start rate lip
  obtain ⟨hFlow,forward,backward,hF,hB,hJ,hDisp,hSecond⟩ := geo
  refine ⟨Φ,hFlow,start,forward,backward,hF,hB,hJ,hDisp,?_,?_⟩
  · intro t x
    simpa only [V₀,Real.coe_toNNReal _ H₀] using hSecond t x
  · have vpos : 0 ≤ 6*(D:ℝ)*(2*X^qHead+1) := by positivity
    change (J:ℝ)*(↑(Real.toNNReal (1+6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1)):ℝ) ≤ _
    rw [Real.coe_toNNReal _ (add_nonneg zero_le_one (mul_nonneg vpos (Real.exp_nonneg _)))]
    have normalized : 1+6*(D:ℝ)*(2*X^qHead+1)*Real.exp 1 ≤ (1+Real.exp 1)*freq := by
      calc
        _ ≤ 1+freq*Real.exp 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_right head (Real.exp_nonneg _))
        _ ≤ freq+freq*Real.exp 1 := add_le_add hf le_rfl
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left normalized J.coe_nonneg).trans_eq (mul_assoc _ _ _).symm

end ChaplyginBlowup.Seed
