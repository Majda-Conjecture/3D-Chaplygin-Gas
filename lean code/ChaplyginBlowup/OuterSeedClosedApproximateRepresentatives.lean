import ChaplyginBlowup.OuterSeedClosedOriginalFields
import ChaplyginBlowup.OuterClosedJointCoefficientExtension
import ChaplyginBlowup.OuterClosedCompactBackgroundTraces

/-! The finite seed has a global C² representative equal to the physical
phase sum on both faces of the closed cylinder. Its first two time traces
have every finite spatial Sobolev order. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

private theorem compact_sound_newton_representatives {T : ℝ} (hT : 0 < T)
    {K : Set Space} (compact : IsCompact K) {U : SpaceTime → SoundState} :
    let I := Icc 0 T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ U S → (∀ t ∈ I, ∀ x ∉ K, U (t,x) = (0,1)) →
    ∃ G : SpaceTime → SoundState,
      ContDiff ℝ 2 G ∧ EqOn G U S ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => soundPerturbation (fun z => (G z).fst) (fun z => (G z).snd) (t,x))) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (fun z => (G z).snd) 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (fun z => (G z).fst) 0) := by
  intro I S smooth off
  let F (z : SpaceTime) := soundFibreEquiv (U z)
  have sF : ContDiffOn ℝ ∞ F S := soundFibreEquiv.contDiff.comp_contDiffOn smooth
  obtain ⟨E,sE,sliceE,same⟩ := exists_joint_contDiffTwo_extension_of_closed_smooth hT (f := F) sF
  let G (z : SpaceTime) := soundFibreEquiv.symm (E z)
  let c (z : SpaceTime) := (G z).snd
  let v (z : SpaceTime) := (G z).fst
  have sG : ContDiff ℝ 2 G := soundFibreEquiv.symm.contDiff.comp sE
  have read (z : SpaceTime) (hz : z ∈ S) : G z = U z := by
    change soundFibreEquiv.symm (E z) = U z
    rw [same hz]
    exact soundFibreEquiv.symm_apply_apply _
  have pathsC := closedSobolevPath_of_compact_perturbation hT compact c 1 (smooth.snd.congr fun z hz => congrArg Prod.snd (read z hz)) (by
    intro t ht x hx
    exact (congrArg Prod.snd (read (t,x) ⟨ht,mem_univ _⟩)).trans (congrArg Prod.snd (off t ht x hx)))
  have pathsV := closedSobolevPath_of_compact_perturbation hT compact v 0 (smooth.fst.congr fun z hz => congrArg Prod.fst (read z hz)) (by
    intro t ht x hx
    exact (congrArg Prod.fst (read (t,x) ⟨ht,mem_univ _⟩)).trans (congrArg Prod.fst (off t ht x hx)))
  have spatial (t : I) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) := by
    have sG' : ContDiff ℝ ∞ (fun x => G (t,x)) := soundFibreEquiv.symm.contDiff.comp (sliceE t)
    exact energyPairMap.contDiff.comp ((sG'.snd.sub contDiff_const).prodMk sG'.fst)
  exact ⟨G,sG,fun z hz => read z hz,spatial,pathsC,pathsV⟩

set_option maxHeartbeats 6500000 in
theorem PreparedFiniteSeedHistory.closed_approximate_representatives
    {X τ μ speed A Q At Qt B Rn P r M Mt : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) {freq : ℝ} :
    let T := τ/μ
    let hT := div_pos hτ hμ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∃ G : SpaceTime → SoundState,
      ContDiff ℝ 2 G ∧ EqOn G U S ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => soundPerturbation (fun z => (G z).fst) (fun z => (G z).snd) (t,x))) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (fun z => (G z).snd) 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (fun z => (G z).fst) 0) := by
  intro T hT I S W U
  let support := K ∪ Metric.closedBall (0:Space) (2+T)
  have properties := data
  obtain ⟨_,_,_,_,_,_,smW,smφ,_,_,_,parentRest,_,_,_,_,_,_,_,_,_,_,_,_,_,compact,profiles,_⟩ := properties
  have smooth : ContDiffOn ℝ ∞ U S := by
    have phase : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (smφ.const_smul freq)
    exact smW.add (ContDiffOn.sum fun j hj =>
      ((profiles j hj).1.comp phase (fun y hy => ⟨hy,mem_univ _⟩)).const_smul ((freq⁻¹)^j))
  have hSupport : IsCompact support := compact.union (isCompact_closedBall _ _)
  have off (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ support) : U (t,x) = (0,1) := by
    have awayK : x ∉ K := fun h => hx (Or.inl h)
    have awayB : 2+T < ‖x‖ := lt_of_not_ge fun h => hx (Or.inr
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using h))
    change W (t,x)+(∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ (t,x))) = _
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [show V j (phaseGraph freq φ (t,x)) = 0 from (profiles j hj).2.2 t ht x awayK _,smul_zero]),add_zero]
    exact parentRest t ht x awayB
  exact compact_sound_newton_representatives hT hSupport (U := U) smooth off

end ChaplyginBlowup.Seed
