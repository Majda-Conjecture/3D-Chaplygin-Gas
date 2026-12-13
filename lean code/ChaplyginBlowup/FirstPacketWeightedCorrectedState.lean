import ChaplyginBlowup.FirstPacketExactStateFlowAtRadius
import ChaplyginBlowup.SeedWeightedStateClass
import ChaplyginBlowup.NewtonWeightedPhysicalSoundTimeClass

/-! All-order weighted state bounds for the actual corrected solution on
its own radius. The exponent is uniform before cutoff and frequency. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 8500 in
set_option maxHeartbeats 20000000 in
theorem exists_first_packet_weighted_corrected_state :
    ∃ Cw : ℝ, 0 < Cw ∧
      ∀ {T freq R : ℝ} {hT : 0 < T} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b : ℕ} {hb : 6 ≤ b}
        {N : ℕ} {Z₀ : SpaceTime → SoundState} {corrected : Flow}
        {Cinv κ₀ Qmax ε C Bphys γ Cq Dq : ℝ}, 0 ≤ γ →
        FirstPacketExactStateFlowAtRadius hT hf hR q bLin b hb N Z₀ corrected Cinv κ₀ Qmax ε C Bphys γ Cq Dq →
        WeightedSeedStateClass corrected T (5/4) R (Cw*(1+Real.log freq)) ∧
          ContDiffOn ℝ ∞ (fun w : SpaceTime => (corrected.v w.1 w.2,(corrected.ρ w.1 w.2)⁻¹))
            (Icc 0 T ×ˢ (univ : Set Space)) ∧
          ∀ (t : Icc (0:ℝ) T) x, ‖corrected.v t x‖ ≤ 1 := by
  obtain ⟨Cw,hCw,read⟩ := exists_weightedPhysicalSoundTimeClass_of_carlemanOrderNorm (B := 2) (by norm_num)
  refine ⟨Cw,hCw,?_⟩
  intro T freq R hT hf hR q bLin b hb N Z₀ corrected Cinv κ₀ Qmax ε C Bphys γ Cq Dq hγ data
  obtain ⟨_slices,base,_rep,_reflected,_finite,joint,_trial,z,u,_U,_ζ,identity,_solves,_initial,
    _decay,_spatial,_parity,range,_order,_loss,_history,gate,price,_bound,_constraint,trace,smooth,_⟩ := data
  let G := 1+Real.log freq
  let p := zero_lt_one.trans_le hf
  let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
  have hG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hf)
  have logFreq : Real.log freq ≤ G := le_add_of_nonneg_left zero_le_one
  have signedLoss : -((N:ℝ)*Real.log freq)+Cq*G ≤ 0 := by
    change (Cq+γ)*G ≤ (N:ℝ)*Real.log freq at gate
    rw [add_mul] at gate
    linarith only [gate,mul_nonneg hγ (zero_le_one.trans hG)]
  have baseBound : carlemanOrderNorm G freq lower base ≤ ENNReal.ofReal (Real.exp (2*G)) :=
    le_self_add.trans joint
  have small : carlemanOrderNorm ((3/2:ℝ)*G) freq lower z ≤ 1 :=
    price.trans ((ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr signedLoss)).trans_eq ENNReal.ofReal_one)
  have total := scaledSoundNewtonTotalGauge_le hT p hG (by norm_num : (0:ℝ) ≤ 2) b base z baseBound small
  have stateEq (t : Icc (0:ℝ) T) (x : Space) : flowSoundField corrected (t,x) = u t x := by
    rw [identity]
    change energyPairMap (((((u (projIcc 0 T hT.le (t:ℝ)) x).fst+1)⁻¹)⁻¹)-1,
      (u (projIcc 0 T hT.le (t:ℝ)) x).snd) = u t x
    rw [projIcc_of_mem hT.le t.property,inv_inv,add_sub_cancel_right]
    rfl
  have physicalSmooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (corrected.v w.1 w.2,(corrected.ρ w.1 w.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) := by
    have velocity := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn smooth
    have sound := ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn smooth).add (contDiffOn_const (c := (1:ℝ)))
    apply (velocity.prodMk sound).congr
    intro w _
    rw [identity]
    exact Prod.ext rfl (inv_inv _)
  have continuousPhysical (t : Icc (0:ℝ) T) : Continuous fun x => flowSoundField corrected (t,x) := by
    have slice := physicalSmooth.continuousOn.comp_continuous (continuous_const.prodMk (continuous_id (X := Space)))
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    exact energyPairMap.continuous.comp ((slice.snd.sub continuous_const).prodMk slice.fst)
  have physicalTrace (t : Icc (0:ℝ) T) :
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b (base+z) t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight (5/4) R x • flowSoundField corrected (t,x) := by
    filter_upwards [trace t] with x hx
    rw [hx,stateEq t x]
  have weighted : WeightedSeedStateClass corrected T (5/4) R (Cw*G) :=
    read hT hf hG logFreq (by positivity : 0 ≤ 2*Real.exp (2*G)) le_rfl (by norm_num : 0 ≤ (5:ℝ)/4)
      (by norm_num) hR ((by decide : 4 ≤ 6).trans hb) (base+z) (fun t x => flowSoundField corrected (t,x))
      total continuousPhysical physicalTrace
  refine ⟨weighted,physicalSmooth,?_⟩
  intro t x
  have values := range t x
  rw [← flowSoundField_snd corrected (t,x),stateEq t x]
  linarith only [values.2.1,values.2.2]

end ChaplyginBlowup.Seed
