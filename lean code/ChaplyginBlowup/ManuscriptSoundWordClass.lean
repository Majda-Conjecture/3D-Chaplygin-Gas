import ChaplyginBlowup.ScaledSoundNewtonAllOrderPhysicalBudget
import ChaplyginBlowup.NewtonPhysicalDerivativeClass

/-! One Carleman graph of the physical state gives one weighted
derivative class for values and both retained time derivatives. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton Sobolev

set_option synthInstance.maxHeartbeats 500000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 20000000 in
theorem exists_manuscriptSoundWordClass_of_carleman {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq a R G M : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 1 ≤ G → Real.log freq ≤ G →
      0 ≤ M → M ≤ 2*Real.exp (B*G) → ∀ {b : ℕ}, 4 ≤ b →
      let p := zero_lt_one.trans_le hf
      let E : Type := ScaledSoundCorrectionSpace hT.le p b
      let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
      let P (m : ℕ) : X m →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      ∀ (base : E), carlemanOrderNorm ((3/2:ℝ)*G) freq P base ≤ ENNReal.ofReal M →
      ∀ (U : Fin 3 → List Space → Trace T EnergySpace),
      (∀ i n t, HasSpatialWeakDerivativesTo n (fun l => U i l t)) →
      (∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t) →
      U 0 [] = scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b base →
      ∀ (z : Fin 3 → Icc (0:ℝ) T → Space → AcousticFibre),
      (∀ i t, Continuous (z i t)) →
      (∀ i t, (U i [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • z i t x) →
      ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ C*G ∧
        ∀ (m : ℕ), let bound := H*K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16)
        (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ bound) ∧
        ∀ i (w : List (Fin 3)), w.length ≤ m → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a R x*‖orderedDerivative (w.map axis) (z i t) x‖ ≤ bound := by
  obtain ⟨L,hL,hWeight⟩ := exists_weightedSoundTimeJetBounds_of_carlemanOrderNorm
  let D := max 1 L
  have hD₁ : 1 ≤ D := le_max_left _ _
  obtain ⟨C,hC,hClass⟩ := exists_physicalDerivativeClass_of_Newton_order_weights
    (D := D) (zero_lt_one.trans_le hD₁) hB
  refine ⟨C,hC,?_⟩
  intro T freq a R G M hT hf ha ha' hR hG hFreq hM hMcap b hb p E X P base hNorm U hU hUt hBase z hz hRep
  obtain ⟨H,K,A,hH,hK,hA,hCost,hBound⟩ := hClass hf hG hFreq hM hMcap
  refine ⟨H,K,A,hH,hK,hA,hCost,?_⟩
  intro m bound
  let Q := freq^(m+4)*(M*DerivativeWeight.weight m ((3/2:ℝ)*G) freq)
  have hQ : 0 ≤ Q := by dsimp only [Q,DerivativeWeight.weight]; positivity
  have hPref : 1 ≤ (2:ℝ)^(m+4*(m+1)^3) := one_le_pow₀ one_le_two
  obtain ⟨hSob,hPoint⟩ := @hWeight T freq a R ((3/2:ℝ)*G) M hT hf ha ha' hR hM b hb base hNorm U hU hUt hBase z hz hRep m
  refine ⟨fun i => ?_,fun i w hw t x => ?_⟩
  · calc
      _ ≤ Q := hSob i
      _ ≤ D*Q := le_mul_of_one_le_left hQ hD₁
      _ ≤ (2:ℝ)^(m+4*(m+1)^3)*(D*Q) := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hD₁) hQ) hPref
      _ ≤ bound := hBound m
  · calc
      _ ≤ (2:ℝ)^(m+4*(m+1)^3)*(L*Q) := hPoint i w hw t x
      _ ≤ (2:ℝ)^(m+4*(m+1)^3)*(D*Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ) (by positivity)
      _ ≤ bound := hBound m

end ChaplyginBlowup.Acoustic
