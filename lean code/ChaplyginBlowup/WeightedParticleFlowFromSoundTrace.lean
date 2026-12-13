import ChaplyginBlowup.ClosedSlabCompleteFlowTameBound
import ChaplyginBlowup.WeightedPhysicalSobolevFlowInput
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths
import ChaplyginBlowup.ClosedBackgroundSobolevPath

/-! The weighted flow displacement estimates use the velocity of the
Newton solution and its own closed Sobolev trace. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxRecDepth 6500 in
set_option maxHeartbeats 38000000 in
theorem completeFlow_weightedDisplacement_of_soundTrace {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (hStart : ∀ x, X (0,x) = x) (hv : ContDiff ℝ 2 v) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {K : ℝ} (hK : 1 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    {a R L Mvel : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hL : 1 ≤ L) (hMvel : 0 ≤ Mvel)
    (hSpeed : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ Mvel)
    (hLow : ∀ (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L)
    (hUpper : a ≤ (3:ℝ)/2) (hR₁ : 1 ≤ R)
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t))
    (z : Icc (0:ℝ) T → Space → AcousticFibre) (hz : ∀ t, Continuous (z t))
    (hRep : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • z t x)
    (hVel : ∀ (t : Icc (0:ℝ) T) x, (z t x).snd = v (t,x))
    {r : ℕ} (hr : 2 ≤ r) :
    let I := Icc (0:ℝ) T
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let Y (s t : I) (x : Space) := X (t,V s x)
    let C := (1+Mvel*T/R)^(2*a)*(6*K^6)
    let J := C^(1/2:ℝ)
    let m := r-1
    let Q := 1+K^2
    let C₀ := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
    let C₁ := 2*(m:ℝ)+|a|/R
    let E := (1+T)*L*C₀^(r+1)*C₁^((m:ℝ)^2/2)
    let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
    let D (u : ℝ) := ∑ j : Fin r, lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => v (u,x))) 2 μ
    ∀ (j : Fin r) (s t : I),
      let Z := iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)
      MemLp Z 2 μ ∧ lpNorm Z 2 μ ≤ (2*((N:ℝ)+1)*E)^r*J*Q^(2*r)*(∫ u in I, D u) := by
  intro I μ Y C J m Q C₀ C₁ E N D
  let Vproj := WithLp.sndL 2 ℝ ℝ Space
  let M (n : ℕ) := (3:ℝ)^n*((2:ℝ)^(n+4*(n+1)^3)*((2:ℝ)^n*(‖Vproj‖*‖spatialSobolevTraceSize U n‖)))
  have hM (n : ℕ) : 0 ≤ M n := by dsimp only [M]; positivity
  have hVelocity (n : ℕ) (_hn : n ≤ r) (t : I) :
      MemLp (iteratedFDeriv ℝ n (fun x => v (t,x))) 2 μ ∧
        lpNorm (iteratedFDeriv ℝ n (fun x => v (t,x))) 2 μ ≤ M n := by
    have hv : (fun x => Vproj (z t x)) = fun x => v (t,x) := funext (hVel t)
    have h := weightedPhysicalJetBounds_of_projectedSoundTrace ha hUpper hR₁ Vproj U hU z hz hRep n t
    dsimp only at h
    rw [hv] at h
    exact h
  have hvData := Pv.physical_coefficients isOpen_univ hv.contDiffOn (subset_univ _)
  obtain ⟨Ftime,path,hPath,hAX,hPX,hEq⟩ := exists_particle_paths_of_closed_flow hT.le (zero_le_one.trans hL)
    (fun t ht => hFlow.path_rate ⟨t,ht⟩) hStart hvData.1 hvData.2.2.2.1 hLow
  exact completeFlow_weightedDisplacement_of_closedPath hT hFlow Ftime hPath hAX hPX hEq hK hF hG
    V hV hXV hVX ha hR hL hMvel hSpeed hLow hr M hM hVelocity

end ChaplyginBlowup.Acoustic
