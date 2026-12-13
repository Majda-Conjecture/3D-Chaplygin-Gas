import ChaplyginBlowup.FirstPacketPreparedTrialFromSpatialHessian
import ChaplyginBlowup.OuterPreparedSeedWeightedGraph

/-! The actual finite sound perturbation and its reflected graph base, in
the form consumed by the closed-slab exact Newton correction. -/

noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 15500000 in
def FirstPacketReflectedNewtonInputsAtRadius {T freq R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hR : 1 ≤ R)
    (bLin b : ℕ) (hb : 6 ≤ b) (N : ℕ) (U : SpaceTime → SoundState)
    (Cinv κ₀ Qmax ε C Bphys γ : ℝ) : Prop :=
  let G := 1+Real.log freq
  let d₀ := 1+bLin+9
  let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
  let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
  let p := zero_lt_one.trans_le hf
  let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
  let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
  let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
  let Aop := weightedSoundRestLinear hT.le p b (5/4) (zero_lt_one.trans_le hR)
  let Bop := weightedSoundBilinear hT.le p (by norm_num : 0 ≤ (5:ℝ)/4)
    (zero_lt_one.trans_le hR) b ((by decide : 2 ≤ 6).trans hb)
  let AL := angularFourierFactor • Aop
  let BB := angularFourierFactor • Bop
  let u₀ (t : Icc (0:ℝ) T) (x : Space) := soundFibreEquiv (U (t,x))-soundRest
  (∀ t, Continuous (u₀ t)) ∧
  ∃ base : ScaledSoundCorrectionSpace hT.le p b,
    (∀ t : Icc (0:ℝ) T, (trace base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • u₀ t x) ∧
    trace base = soundTraceReflection T (trace base) ∧
    carlemanOrderNorm G freq lower base ≠ ⊤ ∧
    carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*
      carlemanOrderNorm G freq readout (AL base+BB base base) ≤
        ENNReal.ofReal (Real.exp (2*G)) ∧
    ManuscriptNewtonTrialNeighborhood hT.le p (1/2) 2 (1/2) Cinv κ₀ Qmax ε C dLow Bphys G
      (5/4) R γ bLin b base

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 15500000 in
theorem FirstPacketPhysicalTrialAtRadius.reflected_newton_inputs
    {T freq R : ℝ} {hT : 0 < T} {hf : 1 ≤ freq} {hR : 1 ≤ R}
    {bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {U : SpaceTime → SoundState}
    {Cinv κ₀ Qmax ε C Bphys γ : ℝ}
    (trial : FirstPacketPhysicalTrialAtRadius hT hf hR bLin b hb N U Cinv κ₀ Qmax ε C Bphys γ)
    (cont : ContinuousOn U (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (parity : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), U (soundSpaceReflect z) = soundStateReflect (U z)) :
    FirstPacketReflectedNewtonInputsAtRadius hT hf hR bLin b hb N U Cinv κ₀ Qmax ε C Bphys γ := by
  unfold FirstPacketReflectedNewtonInputsAtRadius
  intro G d₀ k₀ dLow p lower readout trace Aop Bop AL BB u₀
  obtain ⟨base,rep,finite,joint,neighborhood⟩ := trial
  have slice (t : Icc (0:ℝ) T) : Continuous (u₀ t) :=
    (soundFibreEquiv.continuous.comp (cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨t.property,mem_univ x⟩))).sub continuous_const
  have reflect := closed_weighted_trace_reflection_of_physical_parity hT (5/4) R U (trace base) cont rep
    (fun z hz => parity z ⟨Ico_subset_Icc_self hz.1,hz.2⟩)
  have source : AL base+BB base base = angularFourierFactor • (Aop base+Bop base base) :=
    (smul_add angularFourierFactor (Aop base) (Bop base base)).symm
  exact ⟨slice,base,rep,reflect,finite,by simpa only [source] using joint,neighborhood⟩

end ChaplyginBlowup.Seed
