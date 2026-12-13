import ChaplyginBlowup.OuterActualSeedExactCorrectionAtMach
import ChaplyginBlowup.NewtonWeightedPhysicalSoundTimeClass
import ChaplyginBlowup.SeedWeightedStateClass

/-! The Newton sum of the selected approximate state and correction
gives all three time layers of the same exact seed. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev Newton

/-- Restrict the physical state class to the time interval of a new packet.
The weight, spatial derivatives, and derivative-class constants stay fixed. -/
theorem WeightedSeedStateClass.restrict_time
    {T T' aw R B : ℝ} {f : Flow} (h : WeightedSeedStateClass f T' aw R B) (hT : T ≤ T') :
    WeightedSeedStateClass f T aw R B := by
  obtain ⟨ζ,H,K,A,hζ,hRep,hTime,hH,hK,hA,hBudget,hBounds⟩ := h
  let lift (t : Icc (0:ℝ) T) : Icc (0:ℝ) T' := ⟨t,⟨t.property.1,t.property.2.trans hT⟩⟩
  exact ⟨ζ,H,K,A,hζ,fun t x => hRep (lift t) x,hTime,hH,hK,hA,hBudget,
    fun i m t => hBounds i m (lift t)⟩

set_option synthInstance.maxHeartbeats 500000 in
set_option maxRecDepth 7000 in
set_option maxHeartbeats 16000000 in
/-- Read the physical state class of the selected exact seed directly
from its own Newton sum on the original weight and closed cylinder. -/
theorem exists_weighted_seed_state_of_exact_newton_graph :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T freq R G : ℝ} {N b : ℕ} {U : SpaceTime → SoundState} {f : Flow},
        1 ≤ G → Real.log freq ≤ G → 4 ≤ b →
        (graph : ExactSeedNewtonGraph T freq R G N b U f) →
        ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
          (Icc 0 T ×ˢ (univ : Set Space)) →
        WeightedSeedStateClass f T (5/4) R (C*G) := by
  obtain ⟨C,hC,read⟩ := exists_weightedPhysicalSoundTimeClass_of_carlemanOrderNorm
    (B := 2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro T freq R G N b U f hG hLog hb graph hs
  let entry := graph.entry
  let p := zero_lt_one.trans_le entry.frequency_lower
  let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) entry.time_pos.le p 2
    (Nat.le_add_right b m)
  have hBase : carlemanOrderNorm G freq P entry.base ≤ ENNReal.ofReal (Real.exp (2*G)) := by
    have all := entry.budget
    exact le_self_add.trans all
  have hOne : Real.exp (-graph.γ*G) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr graph.trialExponentPos.le) (zero_le_one.trans hG))
  have hz : carlemanOrderNorm ((3/2:ℝ)*G) freq P graph.correction ≤ 1 :=
    graph.correction_le.trans ((ENNReal.ofReal_le_ofReal hOne).trans_eq ENNReal.ofReal_one)
  have hsummed := scaledSoundNewtonTotalGauge_le entry.time_pos p hG
    (by norm_num : (0:ℝ) ≤ 2) b entry.base graph.correction hBase hz
  let u (t : Icc (0:ℝ) T) (x : Space) := flowSoundField f (t,x)
  have hU (t : Icc (0:ℝ) T) : Continuous (u t) := by
    have hSlice := hs.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_id : Continuous (id : Space → Space)))
      (fun x => ⟨t.property,mem_univ x⟩)
    exact energyPairMap.continuous.comp ((hSlice.snd.sub continuous_const).prodMk hSlice.fst)
  exact read entry.time_pos entry.frequency_lower hG hLog
    (by positivity : 0 ≤ 2*Real.exp (2*G)) le_rfl
    (by norm_num : (0:ℝ) ≤ 5/4) (by norm_num) entry.radius_lower hb
    (entry.base+graph.correction) u hsummed hU graph.closedTrace

end ChaplyginBlowup.Seed
