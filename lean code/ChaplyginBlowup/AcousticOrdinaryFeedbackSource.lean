import ChaplyginBlowup.AcousticEnergyCurve
import ChaplyginBlowup.SlabOrdinaryL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The mass residual contributes an L² scalar source. The whole feedback
may first be estimated in the ordinary source norm to establish finiteness. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Dyadic Helmholtz

set_option maxHeartbeats 3600000 in
theorem exists_acousticOrdinaryFeedbackSource {T : ℝ} (U H : Variables ℝ)
    (hH : H.Sobolev (timeMeasure T))
    (hU₂ : MemLp U.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hH₂ : MemLp H.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)))
    {γ : SpaceTime → ℝ} (hγ : MemLp γ ⊤ ((timeMeasure T).prod (volume : Measure Space))) :
    ∃ O : Variables ℝ, O.Sobolev (timeMeasure T) ∧
      O.p = (fun z => H.p z+2*γ z*U.p z) ∧ O.q = H.q ∧ O.potential = H.potential ∧
      ordinaryNorm (timeMeasure T) O.kinetic ≠ ⊤ := by
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let K := WithLp.fstL 2 ℝ ℝ Space
  have hP : MemLp U.p 2 μ := by
    have h := K.lipschitz.comp_memLp K.map_zero hU₂
    change MemLp (K ∘ U.kineticPair) 2 μ at h
    exact h
  let G (z : SpaceTime) := 2*γ z*U.p z
  have hG : MemLp G 2 μ := by
    exact hP.mul' (p := ⊤) (r := 2) (hγ.const_mul 2)
  let O : Variables ℝ := ⟨H.p+G,H.q,H.potential⟩
  have hW : O.Sobolev (timeMeasure T) := ⟨hH.p_meas.add hG.1,hH.q_meas,hH.potential_meas,hH.slices⟩
  let L := energyPairMap.comp (inl ℝ ℝ Space)
  have hg : MemLp (L ∘ G) 2 μ := L.lipschitz.comp_memLp L.map_zero hG
  have hp : O.kineticPair = H.kineticPair+L ∘ G := by
    funext z
    change energyPairMap (H.p z+G z,H.q z) = energyPairMap (H.p z,H.q z)+energyPairMap (G z,0)
    rw [← map_add]
    simp only [Prod.mk_add_mk,add_zero]
  have hO₂ : MemLp O.kineticPair 2 μ := hp ▸ (hH₂.add hg)
  exact ⟨O,hW,rfl,rfl,rfl,Variables.ordinaryNorm_finite_of_kineticPair_memLp hO₂⟩

end ChaplyginBlowup.Acoustic
