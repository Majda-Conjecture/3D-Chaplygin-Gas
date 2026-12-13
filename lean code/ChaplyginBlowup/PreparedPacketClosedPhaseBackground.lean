import ChaplyginBlowup.PreparedPacketClosedGraphRepresentatives
import ChaplyginBlowup.PreparedPacketClosedPhysicalResidual

/-! The weighted Newton graph and the normalized residual of a general
packet have representatives on the same closed physical slab. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 14000000 in
/-- Read the physical fields from the weighted graph of the full phase
sum, then identify their residual with the remainder of that same sum.
The period and cancellation apply to the full profiles, including their
angular means. The residual identity includes both time endpoints. -/
theorem exists_preparedPacket_closed_background_of_phase_sum
    {T freq a R G p Tparent : ℝ} (hT : 0 < T) (hf : 0 < freq)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hParent : T ≤ Tparent)
    (b N : ℕ) (base : ScaledSoundCorrectionSpace hT.le hf b)
    {u : Flow} (sol : SolvesOn u Tparent) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let Q := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ φ S →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ k < N, EqOn (soundProfileCoefficient N k W φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    carlemanOrderNorm G freq P base ≠ ⊤ →
    (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) →
    ∃ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) U S ∧
      (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => c (t,x))) ∧
      (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      ContDiffOn ℝ ∞ Q Ω ∧
      EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S := by
  intro I S O Ω W U Q P Z hW hφ hV hCancel hFinite hGraph
  have phase : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (hφ.const_smul freq)
  have hU : ContDiffOn ℝ ∞ U S := hW.add (ContDiffOn.sum (fun j hj =>
    (((hV j hj).1.comp phase (fun _ hz => ⟨hz,mem_univ _⟩)).const_smul ((freq⁻¹)^j))))
  obtain ⟨v,c,hv,hc,hEq,hSlice,hRep,hPathC,hPathV⟩ :=
    exists_preparedPacket_closed_representatives_of_graph hT hf ha ha' hR b base U hFinite hU hGraph
  have hOld := soundJetResidualWithin_zero_of_exact_parent hT hParent sol hW
  obtain ⟨hQ,hResidual⟩ := preparedPacket_soundResidual_of_closed_phase_sum hT hf N W φ V
    hW hφ hV hCancel hOld (fun z => (v z,c z)) (hv.prodMk hc) hEq
  exact ⟨v,c,hv,hc,hEq,hSlice,hRep,hPathC,hPathV,hQ,hResidual⟩

end ChaplyginBlowup.Acoustic
