import ChaplyginBlowup.PreparedPacketClosedGraphRepresentatives
import ChaplyginBlowup.PreparedPacketGraphDerivativeCaps
import ChaplyginBlowup.SoundProfileResidualClosedRepresentative

/-! Use one prepared graph for the closed physical background, its
actual normalized residual identity, and its derivative caps. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 18500000 in
theorem exists_preparedPacket_measuredClosedGraph :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq a R G : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → ∀ {b : ℕ}, 6 ≤ b →
      let p := zero_lt_one.trans_le hf
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let E := ScaledSoundCorrectionSpace hT.le p b
      let P (m : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base : E) (N : ℕ) (U : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (Q : SoundProfile),
      carlemanOrderNorm G freq P base ≠ ⊤ → ContDiffOn ℝ ∞ U S →
      (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m), P m u = base) →
      (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) →
      EqOn (fun z => freq^N • soundJetResidual (U z) (fderivWithin ℝ U S z)) (Q ∘ phaseGraph freq φ) S →
      let K := C*(freq^6*‖base‖)
      ∃ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
        ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun z => (v z,c z)) U S ∧
        Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧ Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
        (∀ t : I, (Z base t : Space → AcousticFibre) =ᵐ[volume]
          fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) ∧
        EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S ∧
        (∀ (t : I) x, let z : SpaceTime := (t,x)
          ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K) ∧
        ∀ t ∈ I, LipschitzWith (Real.toNNReal K) (fun x => velocityJacobian v (t,x)) := by
  obtain ⟨C,hC,hDer⟩ := exists_preparedPacket_graphDerivativeCaps
  refine ⟨C,hC,?_⟩
  intro T freq a R G hT hf ha ha' hR b hb p I S E P Z base N U φ Q hFinite hU hLift hGraph hQ K
  obtain ⟨v,c,hv,hc,hAgree,hSlice,hRep,hPc,hPv⟩ :=
    exists_preparedPacket_closed_representatives_of_graph hT p ha ha' hR b base U hFinite hU hGraph
  have hDiff (z : SpaceTime) (_ : z ∈ S) : DifferentiableAt ℝ v z ∧ DifferentiableAt ℝ c z :=
    ⟨hv.differentiable (by norm_num) z,hc.differentiable (by norm_num) z⟩
  have hRes := soundResidual_eqOn_normalizedProfile_of_closed_representative hT p.ne' N U v c φ Q hDiff hAgree hQ
  have hSmooth (t : I) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) :=
    energyPairMap.contDiff.comp (((hSlice t).2.sub contDiff_const).prodMk (hSlice t).1)
  obtain ⟨hK,hLip⟩ := hDer hT hf ha ha' hR hb base hLift c v hc hv hSmooth hRep
  exact ⟨v,c,hv,hc,hAgree,hPc,hPv,hRep,hRes,hK,hLip⟩

end ChaplyginBlowup.Acoustic
