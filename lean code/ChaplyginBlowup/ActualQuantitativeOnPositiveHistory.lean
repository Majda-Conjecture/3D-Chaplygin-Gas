import ChaplyginBlowup.CompactInitialSizeFromPhysicalSeedTraces
import ChaplyginBlowup.FirstPositiveTraceFourierDifference
import ChaplyginBlowup.QuantitativeCompactFamily

/-! The compact singular flow and its absolute initial Fourier bound, constructed
on the same physical positive-layer history for each sufficiently small Mach number. -/

noncomputable section
open Filter Set
open scoped Topology ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
theorem exists_actual_compact_family_at_manuscript_mach_power {s η : ℝ}
    (hs : (5:ℝ)/2 < s) (hη : 0 < η) :
    ∃ D B : ℝ, 0 < D ∧ 0 < B ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∃ (q : ℕ → ℕ) (stages : PositiveOuterLayers μ z q) (u exterior v : Flow)
        (R : ℝ) (e f : EndpointPair stages.limitTime),
        0 < μ ∧ ReferenceOnPositiveOuterLayers stages u ∧ stages.retainsEveryPacket u ∧
        e.restrictsTo u ∧ HasClosedReferenceSound e ∧
        FirstPacketInitialHistoryAtOrder (max 23 (⌈s+8⌉₊+1)) (outerLayerFrequency z 0)
          (stages.layer 0).flow (stages.layer 1).flow ∧
        FirstPositiveTraceDifference s (μ^2/4) (stages.layer 1).flow u ∧
        CompactOnPositiveHistory s stages u exterior v R e f ∧
        dataSize s v.trace ≤ ENNReal.ofReal (B*μ^(1/(1+η):ℝ)) := by
  let p := max 23 (⌈s+8⌉₊+1)
  have hsp : s ≤ (p:ℝ) := calc
    s ≤ (⌈s+8⌉₊:ℝ) + 1 := by linarith only [Nat.le_ceil (s+8)]
    _ ≤ _ := by exact_mod_cast (le_max_right 23 (⌈s+8⌉₊+1))
  have three : 3 ≤ p := (by decide : 3 ≤ 23).trans (le_max_left _ _)
  obtain ⟨D,A,_,hD,hA,L,_,_,_,_,_,_,large,_,built⟩ := exists_actual_positive_reference_at_fixed_mach hs hη
  obtain ⟨C,hC,budget⟩ := eventually_compact_initial_size_from_physical_seed_traces hD
    (by linarith only [hs] : 0 < s) p hsp
  have cpos := zero_lt_one.trans_le hC
  let B := C*(A+1)+1
  refine ⟨D,B,hD,by dsimp only [B]; positivity,?_⟩
  have near : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [built,eventually_reference_retains_every_positive_packet hD,
    eventually_outerManuscriptDerivativeOrder hD p L large,budget,eventually_closed_sound_on_actual_reference hD,
    eventually_first_positive_trace_difference hD p hsp,near.eventually_le_const zero_lt_one]
    with μ selected keep orders price sound diff small
  intro z
  obtain ⟨hμ,stages,_,u,e,_,seedBudget,_,⟨_,_,_,first⟩,⟨_,_,_,literal⟩,ref,rep,_,_,_⟩ := selected
  have peaks := keep ref orders.1 orders.2.1 (three.trans (orders.2.2 1).1) literal
  obtain ⟨exterior,v,R,f,packed⟩ := ref.exists_compact_on_same_history peaks rep ⟨hμ,small⟩ s
  have bound := price stages (orders.2.2 1).1 orders.1 first seedBudget ref packed
  have expo : (1/(1+η):ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+η)).2
    linarith only [hη]
  have sq : μ^2 ≤ μ^(1/(1+η):ℝ) := by
    rw [← Real.rpow_natCast μ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hμ small expo
  have scaled := mul_le_mul_of_nonneg_left (add_le_add_left sq (A*μ^(1/(1+η):ℝ))) cpos.le
  refine ⟨_,stages,u,exterior,v,R,e,f,hμ,ref,peaks,rep,
    sound ref orders.1 orders.2.1 (three.trans (orders.2.2 2).1) e rep,first,
    diff ref orders.1 orders.2.1 (orders.2.2 1).1,packed,bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  dsimp only [B]
  nlinarith only [scaled,sq,sq_nonneg μ]

/-- The Mach-independent constant is selected before the small-data parameter. -/
theorem quantitative_on_actual_positive_history {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) :
    Quantitative s η := by
  obtain ⟨D,B,_,hB,family⟩ := exists_actual_compact_family_at_manuscript_mach_power hs hη
  obtain ⟨radius,hr,atMach⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 family
  apply quantitative_of_compact_family hη hB hr
  intro μ hμ small
  obtain ⟨_,stages,_,_,v,_,_,_,_,ref,_,_,_,_,_,packed,paid⟩ := atMach ⟨hμ,small⟩
  exact ⟨v,stages.limitTime,packed.solves,packed.initial,paid,packed.regular,packed.endpoint,
    packed.blowup,ref.lifespan.2⟩

end ChaplyginBlowup.Seed

namespace ChaplyginBlowup

/-- Theorem 1.1 from the selected physical layers and their compact singular limit. -/
theorem theorem11_on_actual_positive_history : Theorem11 :=
  theorem11_of_quantitative fun _ hs _ hη => Seed.quantitative_on_actual_positive_history hs hη

end ChaplyginBlowup
