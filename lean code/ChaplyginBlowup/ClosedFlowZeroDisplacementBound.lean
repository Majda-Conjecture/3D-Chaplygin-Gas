import ChaplyginBlowup.ClosedSlabCompleteFlowTameBound

/-! The zeroth-order part of the weighted displacement estimate uses
the velocity itself along the same complete forward and backward paths. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

set_option maxHeartbeats 10000000 in
theorem completeFlow_zeroDisplacement_weightedBound_of_closedPath {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P) (hAX : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x +
      integral T hT.le (A.superposition (P x)))
    {K : ℝ} (hK : 1 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x)
    {a R Mvel B : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hMvel : 0 ≤ Mvel) (hB : 0 ≤ B)
    (hSpeed : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ Mvel) :
    let I := Icc (0:ℝ) T
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let Y (s t : I) (x : Space) := X (t,V s x)
    let C := (1+Mvel*T/R)^(2*a)*(6*K^6)
    (∀ t : I, MemLp (fun x => v (t,x)) 2 μ ∧ lpNorm (fun x => v (t,x)) 2 μ ≤ B) →
    ∀ s t : I, let D := fun x => Y s t x-x
      MemLp D 2 μ ∧ lpNorm D 2 μ ≤ |(t:ℝ)-(s:ℝ)| * (C^(1/2:ℝ)*B) := by
  intro I μ Y C hVelocity s t D
  obtain ⟨hC,hGeometry⟩ := completeFlow_measure_of_closedRates hT.le hFlow
    (closedFlow_spatialSlice_contDiff hP hPX) hK hMvel hF hG hSpeed V hV hXV hVX ha hR
  let : SigmaFinite μ := by dsimp only [μ,densityMeasure]; infer_instance
  let W (r : ℝ) (x : Space) := traceExtension hT.le (P (V s x)) r
  have hW (r : ℝ) (hr : r ∈ I) (x : Space) : W r x = Y s ⟨r,hr⟩ x := by
    simpa only [W,traceExtension,projIcc_of_mem hT.le hr,Y] using hPX (V s x) ⟨r,hr⟩
  have hMap (r : ℝ) (hr : r ∈ I) : μ.map (W r) ≤ ENNReal.ofReal C • μ := by
    rw [show W r = Y s ⟨r,hr⟩ from funext (hW r hr)]
    exact (hGeometry s ⟨r,hr⟩).2.1
  have hVel (i : ℕ) (hi : i ≤ 0) (r : ℝ) (hr : r ∈ I) :
      let f := fun x => A.field (projIcc 0 T hT.le r) x
      MemLp (iteratedFDeriv ℝ i f) 2 μ ∧ lpNorm (iteratedFDeriv ℝ i f) 2 μ ≤ B := by
    have he : i = 0 := by omega
    subst i
    intro f
    have hf : f = fun x => v (r,x) := by
      funext x
      dsimp only [f]
      rw [projIcc_of_mem hT.le hr]
      exact hAX ⟨r,hr⟩ x
    have hCont : Continuous (iteratedFDeriv ℝ 0 f) :=
      ((A.smooth (projIcc 0 T hT.le r)).iteratedFDeriv_right (m := ∞) (by simp)).continuous
    have hIn := hVelocity ⟨r,hr⟩
    rw [← hf] at hIn
    have hNorm (x : Space) : ‖f x‖ = ‖iteratedFDeriv ℝ 0 f x‖ := norm_iteratedFDeriv_zero.symm
    have hMem := hIn.1.congr_norm hCont.aestronglyMeasurable (Eventually.of_forall hNorm)
    refine ⟨hMem,?_⟩
    rw [← lpNorm_norm hMem.1]
    have hBound := hIn.2
    rw [← lpNorm_norm hIn.1.1] at hBound
    simpa only [norm_iteratedFDeriv_zero] using hBound
  have hInv (x : Space) : P (V s x) s = x := (hPX _ s).trans (hXV s x)
  have h := completeParticleFlow_weightedDisplacementJet_memLp hT.le A hP hEq (hV s) s t hInv μ
    hC (show (0:ℝ) ≤ 1 by norm_num) 0 (fun _ => B) (fun _ => hB) hMap
    (fun i hi hi' => by omega) hVel
  have hWD : (fun x => W t x-x) = D := funext fun x => congrArg (fun u => u-x) (hW t t.property x)
  change MemLp (iteratedFDeriv ℝ 0 (fun x => W t x-x)) 2 μ ∧
    lpNorm (iteratedFDeriv ℝ 0 (fun x => W t x-x)) 2 μ ≤
      |(t:ℝ)-(s:ℝ)| * (((Nat.factorial 0:ℝ)*1^0)*C^(1/2:ℝ)*∑ _i : Fin (0+1), B) at h
  rw [hWD] at h
  have hDc : Continuous D := ((hGeometry s t).1.continuous).sub continuous_id
  have hNorm (x : Space) : ‖iteratedFDeriv ℝ 0 D x‖ = ‖D x‖ := norm_iteratedFDeriv_zero
  have hMem := h.1.congr_norm hDc.aestronglyMeasurable (Eventually.of_forall hNorm)
  refine ⟨hMem,?_⟩
  rw [← lpNorm_norm hMem.1]
  have hBound := h.2
  rw [← lpNorm_norm h.1.1] at hBound
  have hSum : (∑ _i : Fin (0+1), B) = B := by simp
  simpa only [norm_iteratedFDeriv_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,
    one_mul,hSum] using hBound

end ChaplyginBlowup.Acoustic
