import ChaplyginBlowup.OuterSeedCarlemanFromSeparatedOrders
import ChaplyginBlowup.ScaledSoundSourceNewtonReadout

/-! The original closed traces identify the order embeddings before the
normalized source is read in physical coordinates. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton Sobolev

set_option synthInstance.maxHeartbeats 550000 in
set_option maxHeartbeats 12000000 in
theorem preparedPacket_normalized_graphOrders_of_common_traces
    {T freq G L Ader : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) (hG : 1 ≤ G) (hLog : Real.log freq ≤ G)
    (hL : 1 ≤ L) (hGate : L ≤ freq) (hAd : Ader ≤ G) (b N : ℕ) :
    let p := zero_lt_one.trans_le hf
    let E : Type := ScaledSoundCorrectionSpace hT.le p b
    let E' (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
    let F' (m : ℕ) : Type := ScaledSoundSourceSpace hT.le p (b+m)
    let P (m : ℕ) : E' m →L[ℝ] E := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
    let Q (m : ℕ) : F' m →L[ℝ] Trace T EnergySpace := scaledSoundSourceNewtonReadout hT.le p (b+m)
    ∀ (states : ∀ m, E' m) (sources : ∀ m, F' m),
    let stateTrace (m : ℕ) := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 (b+m) (states m)
    let sourceTrace (m : ℕ) := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 1 (b+m) (sources m)
    (∀ m, stateTrace m = stateTrace 0 ∧ sourceTrace m = sourceTrace 0) →
    (∀ m, ‖states m‖+‖sources m‖ ≤ L^(m+1)*(m.factorial:ℝ)^2*Real.exp (Ader*(m:ℝ)^16)) →
    let base := states 0
    let src := (freq⁻¹)^N • Q 0 (sources 0)
    (∀ m, P m (states m) = base ∧ (freq⁻¹)^N • Q m (sources m) = src) ∧ ‖base‖ ≤ L ∧
    carlemanOrderNorm G freq P base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq Q src ≤ ENNReal.ofReal (Real.exp (2*G)) := by
  intro p E E' F' P Q states sources st sr hTrace hNorm base src
  have hState (m : ℕ) : P m (states m) = base := by
    apply scaledSlabSobolevBaseTrace_injective hT p 2 b
    rw [show scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b (P m (states m)) = st m from
      scaledSlabSobolevBaseTrace_lower hT.le p 2 (Nat.le_add_right b m) (states m)]
    exact (hTrace m).1
  have hSrc (m : ℕ) : (freq⁻¹)^N • Q m (sources m) = src := by
    change (freq⁻¹)^N • (angularFourierFactor • sr m) = (freq⁻¹)^N • (angularFourierFactor • sr 0)
    rw [(hTrace m).2]
  have hBase : ‖base‖ ≤ L := by
    have h := (le_add_of_nonneg_right (norm_nonneg (sources 0))).trans (hNorm 0)
    simpa [base] using h
  refine ⟨fun m => ⟨hState m,hSrc m⟩,hBase,?_⟩
  exact @carleman_budget_of_normalized_orders E (Trace T EnergySpace)
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedAddCommGroup (Trace T EnergySpace))) (inferInstanceAs (NormedSpace ℝ (Trace T EnergySpace)))
    E' F' (fun m => inferInstanceAs (NormedAddCommGroup (E' m))) (fun m => inferInstanceAs (NormedSpace ℝ (E' m)))
    (fun m => inferInstanceAs (NormedAddCommGroup (F' m))) (fun m => inferInstanceAs (NormedSpace ℝ (F' m)))
    P Q base src L G freq Ader (zero_le_one.trans hL) hf hG hLog hAd 1 N
    (by simpa only [pow_one] using hGate) states sources hState hSrc (fun n => by simpa only [one_mul] using hNorm n)

end ChaplyginBlowup.Acoustic
