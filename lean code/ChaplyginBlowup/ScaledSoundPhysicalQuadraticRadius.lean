import ChaplyginBlowup.ScaledSoundPhysicalQuadraticReadouts
import ChaplyginBlowup.NewtonQuadraticRadiusFromCompatibleReadouts
import ChaplyginBlowup.ScaledSlabSobolevRestrictionInjectivity

/-! The actual diagonal sound product satisfies the second Newton
radius estimate, with its constant fixed before the physical slab. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 12000000 in
theorem exists_scaledSoundPhysicalQuadraticRadiusLoss (b : ℕ) (hb : 5 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T a R G freq : ℝ}
      (hT : 0 < T) (hf : 1 ≤ freq), 1 ≤ G → Real.log freq ≤ G →
      (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) →
      let hp := zero_lt_one.trans_le hf
      let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le hp (b+m)
      let Y (m : ℕ) : Type := ScaledSoundSourceSpace hT.le hp (b+m)
      let E : Type := ScaledSoundCorrectionSpace hT.le hp b
      let P (m : ℕ) : X m →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hp 2 (Nat.le_add_right b m)
      let Q (m : ℕ) : Y m →L[ℝ] Trace T EnergySpace := scaledSoundSourceNewtonReadout hT.le hp (b+m)
      let B := weightedSoundBilinear hT.le hp ha (zero_lt_one.trans_le hR) b (by omega)
      ∀ (n : ℕ) (u : E),
      carlemanOrderNorm (iterationRadius 1 (n+1)*G) freq Q (angularFourierFactor • B u u) ≤
        ENNReal.ofReal (Real.exp (K*G*(radiusLoss n)⁻¹^15))*
          (carlemanOrderNorm ((iterationRadius 1 n+radiusLoss n)*G) freq P u)^2 := by
  let hReadouts := exists_scaledSoundPhysicalQuadraticReadouts_with_NewtonCost b hb
  let C := hReadouts.choose
  have hRead := hReadouts.choose_spec
  have hC : 1 ≤ C := hRead.1
  let hRadius := exists_carlemanOrderNorm_diagonal_remainder_from_compatibleReadouts
    (zero_le_one.trans hC)
  let K := hRadius.choose
  refine Exists.intro K (And.intro hRadius.choose_spec.1 ?_)
  intro T a R G freq hT hf hG hLog ha hUpper hR hp X Y E P Q B n u
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT hp 2 (Nat.le_add_right b m)
  have hQ (m : ℕ) : Function.Injective (Q m) := scaledSoundSourceNewtonReadout_injective hT hp (b+m)
  have hLifts (U : ∀ m, X m) (hU : ∀ m, P m (U m) = u) :
      ∃ S : ∀ m, Y m, (∀ m, Q m (S m) = angularFourierFactor • B u u) ∧
        ∀ m, ‖S m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
          (‖U (m+1)‖*‖U 0‖+‖U 0‖*‖U (m+1)‖) := by
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 b
    have hBase (m : ℕ) : scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 (b+m) (U m) = Z u := by
      have hLower : Z (P m (U m)) = scaledSlabSobolevBaseTrace
          (E := AcousticFibre) hT.le hp 2 (b+m) (U m) :=
        scaledSlabSobolevBaseTrace_lower (E := AcousticFibre) hT.le hp 2 (Nat.le_add_right b m) (U m)
      exact hLower.symm.trans (congrArg Z (hU m))
    rcases hRead with ⟨_,hLift⟩
    exact hLift (G := G) hT hf hG hLog ha hUpper hR u U hBase
  have hEstimate := hRadius.choose_spec
  rcases hEstimate with ⟨_,hLoss⟩
  have hResult := @hLoss G freq hG hf hLog E (Trace T EnergySpace)
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E))
    (inferInstanceAs (NormedAddCommGroup (Trace T EnergySpace)))
    (inferInstanceAs (NormedSpace ℝ (Trace T EnergySpace))) X Y
    (fun m => inferInstanceAs (NormedAddCommGroup (X m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (X m)))
    (fun m => inferInstanceAs (NormedAddCommGroup (Y m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (Y m)))
    P Q hP hQ u (angularFourierFactor • B u u) hLifts n
  exact hResult

end ChaplyginBlowup.Acoustic
