import ChaplyginBlowup.AcousticSymmetricForceIdentification

/-! Square integrability of the two scalar right hand sides of the
original weighted acoustic mass equation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13000000 in
theorem AcousticDriveSolution.weighted_scalar_rhs_memLp
    {T a R : ℝ} {hT : 0 < T}
    {c γ f f' : SpaceTime → ℝ} {v u J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J)
    (hC : ∀ᵐ z ∂slabVolume T, c z ≠ 0)
    (hc : MemLp (fun z => c z^2) ∞ (slabVolume T))
    (hInv : MemLp (fun z => (c z^2)⁻¹) ∞ (slabVolume T))
    (hγ : MemLp γ ∞ (slabVolume T))
    (hK : MemLp (weightedSymmetricAcousticFeedback a R c v) ∞ (slabVolume T))
    (hD : MemLp (fun z => c z^2*weightedScalarBase a R c f u z) 2 (slabVolume T)) :
    MemLp (fun z => Y.source.p z+2*γ z*Y.state.p z) 2 (slabVolume T) ∧
      MemLp (fun z => weightedScalarBase a R c f u z+
        weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) 2 (slabVolume T) := by
  let μ := slabVolume T
  let fst := WithLp.fstL 2 ℝ ℝ Space
  let snd := WithLp.sndL 2 ℝ ℝ Space
  have hState : MemLp Y.state.kineticPair 2 μ := by simpa only [μ,slabVolume_eq_prod] using Y.state_l2
  have hSource : MemLp Y.source.kineticPair 2 μ := by simpa only [μ,slabVolume_eq_prod] using Y.source_l2
  have hp : MemLp Y.state.p 2 μ := fst.lipschitz.comp_memLp fst.map_zero hState
  have hq : MemLp Y.state.q 2 μ := snd.lipschitz.comp_memLp snd.map_zero hState
  have hs : MemLp Y.source.p 2 μ := fst.lipschitz.comp_memLp fst.map_zero hSource
  have hγp : MemLp (fun z => 2*γ z*Y.state.p z) 2 μ := hp.mul' (hγ.const_mul 2)
  let P (z : SpaceTime) := c z^2*Y.state.p z
  let w (z : SpaceTime) := energyPairMap (P z,Y.state.q z)
  have hP : MemLp P 2 μ := hp.mul' hc
  have hPair : MemLp (fun z => (P z,Y.state.q z)) 2 μ := by
    refine (hP.norm.add hq.norm).mono' (hP.1.prodMk hq.1) (Eventually.of_forall fun z => ?_)
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hw : MemLp w 2 μ := energyPairMap.lipschitz.comp_memLp energyPairMap.map_zero hPair
  let L (z : SpaceTime) := weightedSymmetricAcousticFeedback a R c v z (w z)
  let L₀ := boundedL2Multiplier hK (hw.toLp w)
  have hL : MemLp L 2 μ := (memLp_congr_ae (by
    filter_upwards [boundedL2Multiplier_ae hK (hw.toLp w),hw.coeFn_toLp] with z hz h
    rw [hz,h])).mp (Lp.memLp L₀)
  have hr : MemLp (fun z => (L z).fst) 2 μ := fst.lipschitz.comp_memLp fst.map_zero hL
  have hFeedback : MemLp (fun z => conjugatingScalarSource (c z) (Y.state.p z) (v z) (Y.state.q z)
      (conjugatingLogGradient a R z.2)) 2 μ := (memLp_congr_ae (by
    filter_upwards [hC] with z hz
    change (c z^2)⁻¹*(L z).fst = _
    have h := weightedSymmetricAcousticFeedback_apply a R c v z (Y.state.p z) (Y.state.q z)
    change (c z^2)⁻¹*(weightedSymmetricAcousticFeedback a R c v z
      (energyPairMap (c z^2*Y.state.p z,Y.state.q z))).fst = _
    rw [h]
    change (c z^2)⁻¹*(c z^2*_) = _
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hz),one_mul])).mp (hr.mul' hInv)
  have hBase : MemLp (weightedScalarBase a R c f u) 2 μ := (memLp_congr_ae (by
    filter_upwards [hC] with z hz
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hz),one_mul])).mp (hD.mul' hInv)
  exact ⟨hs.add hγp, (memLp_congr_ae (Eventually.of_forall fun z => by
    simp only [Pi.add_apply,weightedScalarOperator_apply])).mp (hBase.add (hγp.add hFeedback))⟩

end ChaplyginBlowup.Acoustic
