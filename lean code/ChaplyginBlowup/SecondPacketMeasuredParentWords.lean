import ChaplyginBlowup.FirstChildSecondPacketAtSpatialCenter
import ChaplyginBlowup.SeedClosedParentMeasuredWords
import ChaplyginBlowup.ClosedParentSoundTensorTime

/-! The closed cylinder of the next packet carries the measured sound
and velocity arrays of its actual first exact child. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 11000 in
set_option maxHeartbeats 15000000 in
/-- At each prescribed finite time order the exact parent supplies all
of its measured cylinder words, as well as the pointwise total jets
of the full sound state and its physical components. -/
theorem exists_second_packet_measured_parent_words (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    1 ≤ R' →
    FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let T := child.nextPacketStop
    let v := Function.uncurry child.flow.v
    let c (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
    let W (p : SpaceTime) : SoundState := (v p,c p)
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      Real.log H+Real.log r+A ≤ C*(1+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ∧
      ParentSoundCylinderWords T (5/4) R' A r H N W ∧
      ProfileTotalJetBound T (soundFibreEquiv ∘ W) N 0 A (4*r) (fun _ => H+1) ∧
      ProfileTotalJetBound T c N 0 A (4*r) (fun _ => H+1) ∧
      ProfileTotalJetBound T v N 0 A (4*r) (fun _ => H+1) := by
  obtain ⟨C,hC,measured⟩ := exists_exactParent_cylinderWords_to_order_of_spatial N
  refine ⟨C,hC,?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ activationTime R' child Φ hR window center T v c W
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have sol := window.2.2.2.2.2.2.1
  have smooth := window.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,classes,_⟩ := center.1
  obtain ⟨H₀,r₀,A₀,hH₀,hr₀,hA₀,cost,_,state⟩ := classes R' hR
  have zeroGrade (t : Icc (0:ℝ) T) :
      WeightedSpatialJets (5/4) R' A₀ r₀ H₀ (fun x => flowSoundField child.flow (t,x)) := by
    simpa only [iteratedDerivWithin_zero] using state t 0 (by decide)
  obtain ⟨H,r,A,hH,hr,hA,paid,words⟩ := measured hT le_rfl (by norm_num)
    (zero_lt_one.trans_le hR) le_rfl sol hH₀ hr₀ hA₀ cost zeroGrade smooth
  obtain ⟨full,sound,velocity⟩ := words.full_state_total_jets hT hr (zero_le_one.trans hH) smooth
  exact ⟨H,r,A,hH,hr,hA,paid,words,full,sound,velocity⟩

end ChaplyginBlowup.Seed
