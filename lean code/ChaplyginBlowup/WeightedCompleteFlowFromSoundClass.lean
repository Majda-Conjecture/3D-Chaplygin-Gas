import ChaplyginBlowup.WeightedParticleFlowFromSoundTrace
import ChaplyginBlowup.WeightedFlowVelocityIntegral
import ChaplyginBlowup.CompleteFlowWeightedOrderCost

/-! Apply the complete ordered flow bound at its actual spatial order,
using the same sound graph for the weighted velocity integrals. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev DerivativeWeight

set_option maxHeartbeats 16000000 in
theorem completeFlow_weighted_displacement_of_soundClass
    {T : ℝ} (hT : 0 < T) (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space)
    (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {K a R L Mvel P H A Kder : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hMvel : 0 ≤ Mvel) (hP : 2 ≤ P)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hKder : 1 ≤ Kder) (d r : ℕ) (hr : 2 ≤ r)
    (hTa : 1+T ≤ P^d) (hKa : K ≤ P^d) (hLa : L ≤ P^d) (hDa : 1+Mvel*T/R ≤ P^d)
    (U : List Space → Trace T EnergySpace) (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t)) :
    let I := Set.Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (s t : I) (x : Space) := Φ t ((Φ s).symm x)
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let C := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let Lᵥ := WithLp.sndL 2 ℝ ℝ Space
    let B := (3:ℝ)^r*((2:ℝ)^(r+4*(r+1)^3)*((2:ℝ)^r*(‖Lᵥ‖*(H*weight r A Kder))))
    ClosedSlabFlowRegularity T X v → (∀ x, Φ 0 x = x) →
    (∀ z ∈ S, ‖velocityJacobian X z‖ ≤ K ∧ ‖inverseFlowJacobian X z‖ ≤ K) →
    (∀ s : I, ContDiff ℝ ∞ ((Φ s).symm : Space → Space)) →
    (∀ (t : I) x, ‖v (t,x)‖ ≤ Mvel ∧ ‖velocityJacobian v (t,x)‖ ≤ L) →
    ∀ (u : I → Space → AcousticFibre), (∀ t, Continuous (u t)) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) →
    (∀ t x, (u t x).snd = v (t,x)) → (∀ m, ‖spatialSobolevTraceSize U m‖ ≤ H*weight m A Kder) →
    ∀ (j : Fin r) (s t : I),
      let W := iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)
      MemLp W 2 μ ∧ lpNorm W 2 μ ≤
        (P^((6*d+3)*(r+1)+2*d)*Real.exp ((9+Real.log C)*((r:ℝ)+1)^4))*(T*((r:ℝ)*B)) := by
  intro I S X Y μ C Lᵥ B hFlow hStart hJacob hInv hVelocity u hu hRep hVel hSize j s t W
  let D := fun τ : ℝ => ∑ i : Fin r, lpNorm (iteratedFDeriv ℝ (i.val+1) (fun x => v (τ,x))) 2 μ
  let E := (1+T)*L*((max 1 ‖spatialMatrixAction‖*(3:ℝ)^(r-1))*max 1 ‖spatialOperatorEntries‖)^(r+1)*
    (2*((r-1:ℕ):ℝ)+|a|/R)^(((r-1:ℕ):ℝ)^2/2)
  let J := ((1+Mvel*T/R)^(2*a)*(6*K^6))^(1/2:ℝ)
  let Q := 1+K^2
  let count := Fintype.card (Σ i : Fin r, {c : OrderedFinpartition (i.val+1) // 2 ≤ c.length})
  obtain ⟨hMem,hNorm⟩ := completeFlow_weightedDisplacement_of_soundTrace hT hFlow hStart hv Pv hK
    (fun z hz => (hJacob z hz).1) (fun z hz => (hJacob z hz).2) (fun s => ((Φ s).symm : Space → Space)) hInv
    (fun t x => (Φ t).apply_symm_apply x) (fun t x => (Φ t).symm_apply_apply x)
    ha (zero_lt_one.trans_le hR) hL hMvel (fun t x => (hVelocity t x).1) (fun t x => (hVelocity t x).2)
    ha' hR U hU u hu hRep hVel hr j s t
  have hCap : (2*((count:ℝ)+1)*E)^r*J*Q^(2*r) ≤
      P^((6*d+3)*(r+1)+2*d)*Real.exp ((9+Real.log C)*((r:ℝ)+1)^4) := by
    have hDisp : 0 ≤ Mvel*T := mul_nonneg hMvel hT.le
    have h := completeFlow_weighted_orderCost hT.le hK hL hP ha ha' hR hDisp d r hr hTa hKa hLa hDa
    have hFactors : (max 1 ‖spatialMatrixAction‖*(3:ℝ)^(r-1))*max 1 ‖spatialOperatorEntries‖ = C*(3:ℝ)^(r-1) := by
      dsimp only [C]
      ring
    dsimp only [E,J,Q,count]
    rw [hFactors]
    exact h
  have hIntegral : (∫ τ in I,D τ) ≤ T*((r:ℝ)*B) :=
    completeFlow_velocityIntegral_le_of_soundTrace hT ha ha' hR hH hA hKder r v U u hu hU hRep hVel hSize
  have hNon : 0 ≤ ∫ τ in I,D τ := integral_nonneg fun τ => sum_nonneg fun _ _ => lpNorm_nonneg
  have hNorm' : lpNorm W 2 μ ≤ (2*((count:ℝ)+1)*E)^r*J*Q^(2*r)*(∫ τ in I,D τ) := hNorm
  refine ⟨hMem,hNorm'.trans (mul_le_mul hCap hIntegral hNon ?_)⟩
  positivity

end ChaplyginBlowup.Acoustic
