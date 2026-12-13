import ChaplyginBlowup.PreparedPacketNormalizedGraphOrders
import ChaplyginBlowup.ConjugatingWeight

/-! Actual physical representatives identify each lifted graph with the
same base and give the coupled order bound at the physical Newton source. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev Newton TimeSobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 7000000 in
theorem preparedPacket_normalized_graphOrders_of_physical_traces
    {T freq G L Ader a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hG : 1 ≤ G) (hLog : Real.log freq ≤ G)
    (hL : 1 ≤ L) (hGate : L ≤ freq) (hAd : Ader ≤ G) (b N : ℕ) :
    let p := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
    let Q (m : ℕ) := scaledSoundSourceNewtonReadout hT.le p (b+m)
    ∀ (state normalizedResidual : I → Space → AcousticFibre)
      (states : ∀ m, ScaledSoundCorrectionSpace hT.le p (b+m))
      (sources : ∀ m, ScaledSoundSourceSpace hT.le p (b+m)),
    (∀ m (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (states m) t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • state t x) →
    (∀ m (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 1 (b+m) (sources m) t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • normalizedResidual t x) →
    (∀ m, ‖states m‖+‖sources m‖ ≤ L^(m+1)*(m.factorial:ℝ)^2*Real.exp (Ader*(m:ℝ)^16)) →
    let base := states 0
    let raw := (freq⁻¹)^N • Q 0 (sources 0)
    (∀ m, P m (states m) = base ∧ (freq⁻¹)^N • Q m (sources m) = raw) ∧ ‖base‖ ≤ L ∧
    carlemanOrderNorm G freq P base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq Q raw ≤
      ENNReal.ofReal (Real.exp (2*G)) := by
  intro p I P Q state normalizedResidual states sources hState hSource hSize base raw
  have hTrace (m : ℕ) :
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (states m) =
        scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b base ∧
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 1 (b+m) (sources m) =
        scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 1 b (sources 0) := by
    exact ⟨ContinuousMap.ext (fun t => Lp.ext ((hState m t).trans (hState 0 t).symm)),
      ContinuousMap.ext (fun t => Lp.ext ((hSource m t).trans (hSource 0 t).symm))⟩
  exact preparedPacket_normalized_graphOrders_of_common_traces hT hf hG hLog hL hGate hAd b N states sources hTrace hSize

end ChaplyginBlowup.Acoustic
