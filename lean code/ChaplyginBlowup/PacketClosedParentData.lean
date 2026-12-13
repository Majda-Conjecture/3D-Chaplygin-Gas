import ChaplyginBlowup.NewtonWeightedPhysicalSoundTimeClass
import ChaplyginBlowup.SeedWeightedStateClass
import ChaplyginBlowup.ClosedSlabParticleMapsSmooth
import ChaplyginBlowup.ClosedSlabFlowCongruence
import ChaplyginBlowup.ClosedBackgroundSobolevRestriction
import ChaplyginBlowup.OuterJointClosedBackgroundPath

/-! The universal state constant and the initialized physical particles
that a corrected finite packet supplies to the following packet. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Newton TimeSobolev

/-- This cost of converting the physical Newton state is fixed before
the packet index, retained order, corrected radius and frequency. -/
def packetPhysicalStateCost : ℝ :=
  (exists_weightedPhysicalSoundTimeClass_of_carlemanOrderNorm (B := 2) (by norm_num)).choose

theorem packetPhysicalStateCost_pos : 0 < packetPhysicalStateCost :=
  (exists_weightedPhysicalSoundTimeClass_of_carlemanOrderNorm (B := 2) (by norm_num)).choose_spec.1

/-- The sound speed and velocity of the specified physical solution have
closed-time Sobolev paths, including their first and second time grades. -/
structure PacketClosedBackgroundPaths {T : ℝ} (hT : 0 < T) (f : Flow) : Prop where
  sound : Nonempty (ClosedBackgroundSobolevPath hT (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) 1)
  velocity : Nonempty (ClosedBackgroundSobolevPath hT (Function.uncurry f.v) 0)

theorem PacketClosedBackgroundPaths.restrict_time {S T : ℝ} {hT : 0 < T} {f : Flow}
    (paths : PacketClosedBackgroundPaths hT f) (hS : 0 < S) (hST : S ≤ T) :
    PacketClosedBackgroundPaths hS f := by
  obtain ⟨⟨C⟩,⟨V⟩⟩ := paths
  exact ⟨⟨C.restrict_time hS hST⟩,⟨V.restrict_time hS hST⟩⟩

theorem PacketClosedBackgroundPaths.joint {T : ℝ} {hT : 0 < T} {f : Flow}
    (paths : PacketClosedBackgroundPaths hT f) :
    Nonempty (ClosedBackgroundSobolevPath hT (flowSoundField f) 0) := by
  obtain ⟨⟨C⟩,⟨V⟩⟩ := paths
  exact exists_joint_closed_background_path C V

/-- The state and physical particle maps of a specified corrected solution
on its complete closed slab, including the distortion paid by that solver. -/
def PacketClosedParentData (T R G Bflow : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let X (w : SpaceTime) := Φ w.1 w.2
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  WeightedSeedStateClass f T (5/4) R (packetPhysicalStateCost*G) ∧
  ∃ K : ℝ, 1 ≤ K ∧ Real.log K ≤ Bflow ∧ (∀ x, Φ 0 x = x) ∧
    ClosedSlabFlowRegularity T X (Function.uncurry f.v) ∧
    ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
    (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) ∧
    ∀ hT : 0 < T, PacketClosedBackgroundPaths hT f

theorem PacketClosedParentData.mono_distortion {T R G B B' : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (h : PacketClosedParentData T R G B f Φ) (le : B ≤ B') : PacketClosedParentData T R G B' f Φ := by
  obtain ⟨state,K,hK,bound,rest⟩ := h
  exact ⟨state,K,hK,bound.trans le,rest⟩

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 17000000 in
theorem weightedState_of_packet_correction {T freq R G Cq γ : ℝ} {N b : ℕ}
    (hT : 0 < T) (hf : 1 ≤ freq) (hR : 1 ≤ R) (hb : 4 ≤ b)
    (hG : 1 ≤ G) (hLog : Real.log freq ≤ G) (hγ : 0 ≤ γ)
    (f : Flow) (smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (f.v w.1 w.2,(f.ρ w.1 w.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let p := zero_lt_one.trans_le hf
    let lower (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
    ∀ (base corr : ScaledSoundCorrectionSpace hT.le p b),
      carlemanOrderNorm G freq lower base ≤ ENNReal.ofReal (Real.exp (2*G)) →
      (Cq+γ)*G ≤ (N:ℝ)*Real.log freq →
      carlemanOrderNorm ((3/2:ℝ)*G) freq lower corr ≤
        ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) →
      (∀ t, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b (base+corr) t : Space → AcousticFibre)
        =ᵐ[volume] fun x => conjugatingWeight (5/4) R x • flowSoundField f (t,x)) →
      WeightedSeedStateClass f T (5/4) R (packetPhysicalStateCost*G) := by
  intro p lower base corr baseBound gate price trace
  have signed : -((N:ℝ)*Real.log freq)+Cq*G ≤ 0 := by
    rw [add_mul] at gate
    linarith only [gate,mul_nonneg hγ (zero_le_one.trans hG)]
  have small : carlemanOrderNorm ((3/2:ℝ)*G) freq lower corr ≤ 1 :=
    price.trans ((ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr signed)).trans_eq ENNReal.ofReal_one)
  have total := scaledSoundNewtonTotalGauge_le hT p hG (by norm_num : (0:ℝ) ≤ 2) b base corr baseBound small
  have continuousPhysical (t : Icc (0:ℝ) T) : Continuous fun x => flowSoundField f (t,x) := by
    have slice := smooth.continuousOn.comp_continuous (continuous_const.prodMk (continuous_id (X := Space)))
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    exact energyPairMap.continuous.comp ((slice.snd.sub continuous_const).prodMk slice.fst)
  exact (exists_weightedPhysicalSoundTimeClass_of_carlemanOrderNorm (B := 2) (by norm_num)).choose_spec.2
    hT hf hG hLog (by positivity : 0 ≤ 2*Real.exp (2*G)) le_rfl (by norm_num) (by norm_num)
    hR hb (base+corr) (fun t x => flowSoundField f (t,x)) total continuousPhysical trace

end ChaplyginBlowup.Seed
