import ChaplyginBlowup.SoundSpeed
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! The same exact sound equations hold for a representative agreeing
on the closed slab, including the one-sided derivative at time zero. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup
open Acoustic

/-- Only closed-slab agreement is used. Time-zero derivatives are read
within Ici 0, as in the original physical equations. -/
theorem SoundEquations.of_closed_eqOn
    {T Tparent : ℝ} {v₀ : ℝ → Space → Space} {c₀ : ℝ → Space → ℝ}
    (equations : SoundEquations v₀ c₀ Tparent) (hWindow : T ≤ Tparent)
    {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (sameC : EqOn c (Function.uncurry c₀) (Icc 0 T ×ˢ (univ : Set Space)))
    (sameV : EqOn v (Function.uncurry v₀) (Icc 0 T ×ˢ (univ : Set Space))) :
    SoundEquations (fun t x => v (t,x)) (fun t x => c (t,x)) T := by
  intro t ht x
  have timeEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f g : SpaceTime → E} (same : EqOn f g (Icc 0 T ×ˢ (univ : Set Space))) :
      derivWithin (fun s => f (s,x)) (Ici 0) t = derivWithin (fun s => g (s,x)) (Ici 0) t := by
    apply Filter.EventuallyEq.derivWithin_eq_of_mem ?_ ht.1
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds ht.2)] with s hs hUpper
    exact same ⟨⟨hs,hUpper.le⟩,mem_univ x⟩
  simpa only [timeEq sameC,timeEq sameV,eq_spatial_slice_of_eqOn sameC ⟨ht.1,ht.2.le⟩,
    eq_spatial_slice_of_eqOn sameV ⟨ht.1,ht.2.le⟩,
    sameC (show (t,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨⟨ht.1,ht.2.le⟩,mem_univ x⟩),
    sameV (show (t,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨⟨ht.1,ht.2.le⟩,mem_univ x⟩),
    Function.uncurry_apply_pair] using equations t ⟨ht.1,ht.2.trans_le hWindow⟩ x

end ChaplyginBlowup
