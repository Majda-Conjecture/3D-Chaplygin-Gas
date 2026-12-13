import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphsCommonCost

/-! A transparent certificate for the actual physical Newton graphs.
All orders, traces, physical representatives and the nonlinear source
refer to the stated finite phase sum and its stated residual. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 28000000 in
/-- The graph construction, including its physical representative and
the source identity used by the Newton solver. This is not a trial-neighborhood
or an exact-solution certificate. -/
def PreparedPacketPhysicalNewtonGraphData
    {T freq a Rcorr G : ℝ} (hT : 0 < T) (hf : 1 ≤ freq)
    (ha : 0 ≤ a) (hRcorr : 1 ≤ Rcorr) (b : ℕ) (hb : 6 ≤ b)
    (N : ℕ) (φ : SpaceTime → ℝ) (Z : SpaceTime → SoundState) (Q : SoundProfile) : Prop :=
  let p := zero_lt_one.trans_le hf
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  ∃ L Ader : ℝ, 1 ≤ L ∧ L ≤ freq ∧ Ader ≤ G ∧
    ∃ (states : ∀ n, ScaledSoundCorrectionSpace hT.le p (b+n))
      (sources : ∀ n, ScaledSoundSourceSpace hT.le p (b+n))
      (v : SpaceTime → Space) (c : SpaceTime → ℝ),
    let base := states 0
    let lower (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b n)
    let readout (n : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+n)
    let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
    let Aop := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hRcorr)
    let Bop := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hRcorr) b (by omega)
    let source := angularFourierFactor • (Aop base+Bop base base)
    let Kphys := preparedPacketClosedGraphDerivativeConstant*(freq^6*‖base‖)
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+n) (states n) t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • (soundFibreEquiv (Z (t,x))-soundRest)) ∧
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 1 (b+n) (sources n) t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a Rcorr x • soundFibreEquiv (Q (phaseGraph freq φ (t,x)))) ∧
    (∀ n, ‖states n‖+‖sources n‖ ≤ L^(n+1)*(n.factorial:ℝ)^2*Real.exp (Ader*(n:ℝ)^16)) ∧
    (∀ n, lower n (states n) = base ∧ (freq⁻¹)^N • readout n (sources n) = source) ∧
    ‖base‖ ≤ L ∧ carlemanOrderNorm G freq lower base ≠ ⊤ ∧
    carlemanOrderNorm G freq lower base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq readout source ≤
      ENNReal.ofReal (Real.exp (2*G)) ∧
    ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) Z S ∧
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => c (t,x))) ∧
    Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
    (∀ t : I, (trace base t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a Rcorr x • soundPerturbation v c (t,x)) ∧
    ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) ∧
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S ∧
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      ‖fderiv ℝ c z‖ ≤ Kphys ∧ ‖fderiv ℝ v z‖ ≤ Kphys ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ Kphys) ∧
    ∀ t ∈ I, LipschitzWith (Real.toNNReal Kphys) (fun x => velocityJacobian v (t,x))

end ChaplyginBlowup.Acoustic
