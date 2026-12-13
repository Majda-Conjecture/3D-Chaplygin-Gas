import ChaplyginBlowup.OuterInitialSeedTail
import ChaplyginBlowup.OuterInitialDensityFourierBudget

/-! At an integer order fixed before the Mach number, convert the original
seed and old-window budgets into the Fourier data of the physical reference
velocity and density. -/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The high integer-order constant is fixed before the scale, seed and
time windows. The loss in passing to the density is linear in the original
high sound norm, with the sound range fixed in [1/2,2]. -/
theorem exists_initial_reference_fourier_budget_from_seed (m : ℕ) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ {z : ℝ}, 2 ≤ z →
    ∀ (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (q : ℕ → ℕ), Monotone q → Tendsto q atTop atTop → m ≤ q 0 →
    ∀ (v : ℕ → Space → Space) (a : ℕ → Space → ℝ), (∀ n, ContDiff ℝ ∞ (v n)) →
      (∀ n, ContDiff ℝ ∞ (a n)) →
      (∀ n (w : List (Fin 3)), MemLp (orderedDerivative (w.map axis) (v n)) 2 (volume : Measure Space) ∧
        MemLp (orderedDerivative (w.map axis) (a n)) 2 (volume : Measure Space)) →
    ∀ (D : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
      (E : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ)),
      (∀ n, HasSpatialWeakDerivativesTo (q n) (fun w => D n w (leftEndpoint (hτ n))) ∧
        HasSpatialWeakDerivativesTo (q n) (fun w => E n w (leftEndpoint (hτ n)))) →
      (∀ n, ((D n [] (leftEndpoint (hτ n)) : Space → Space) =ᵐ[volume] fun x => v (n+1) x-v n x) ∧
        ((E n [] (leftEndpoint (hτ n)) : Space → ℝ) =ᵐ[volume] fun x => a (n+1) x-a n x)) →
      (∀ n, ‖spatialSobolevTraceSize (D n) (q n)+spatialSobolevTraceSize (E n) (q n)‖ ≤
        (outerLayerFrequency z n)⁻¹) →
    ∀ (S : List Space → HilbertSpatialL2 Space) (A : List Space → HilbertSpatialL2 ℝ),
      HasSpatialWeakDerivativesTo m S → HasSpatialWeakDerivativesTo m A →
      ((S [] : Space → Space) =ᵐ[volume] v 0) → ((A [] : Space → ℝ) =ᵐ[volume] a 0) →
    ∀ (v₀ : Space → Space) (a₀ : Space → ℝ), ContDiff ℝ ∞ v₀ → ContDiff ℝ ∞ a₀ →
      (∀ x, 1+a₀ x ∈ Icc (2:ℝ)⁻¹ 2) →
      (∀ (w : List (Fin 3)) x, Tendsto (fun n => orderedDerivative (w.map axis) (v n) x)
          atTop (𝓝 (orderedDerivative (w.map axis) v₀ x)) ∧
        Tendsto (fun n => orderedDerivative (w.map axis) (a n) x)
          atTop (𝓝 (orderedDerivative (w.map axis) a₀ x))) →
      let S' (w : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (S w)
      let A' (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (A w)
      ∃ (U G : Fin 3 → Sobolev.SpatialL2) (p g : Sobolev.SpatialL2),
        (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((v₀ x i : ℝ) : ℂ)) ∧
        (∀ i, Sobolev.IsWeightedTransform m (U i) (G i)) ∧
        ((p : Space → ℂ) =ᵐ[volume] fun x => (((1+a₀ x)⁻¹-1 : ℝ) : ℂ)) ∧
        Sobolev.IsWeightedTransform m p g ∧
        Real.sqrt (∑ i, ‖G i‖^2)+‖g‖ ≤ K*(‖spatialSobolevTraceSize S' m‖+
          ‖spatialSobolevTraceSize A' m‖+4*(outerLayerFrequency z 0)⁻¹) := by
  let L := (2:ℝ)^m*(2^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3))*(3:ℝ)^m
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨(2:ℝ)^m*(1+L),mul_pos (by positivity) (add_pos zero_lt_one hL),?_⟩
  intro z hz τ hτ q hq hqTop hmq v a hv ha hMem D E hDE hRep hStep S A hS hA hS₀ hA₀
    v₀ a₀ hv₀ ha₀ hr hLim S' A'
  have hVsize (n : ℕ) := (norm_le_norm_add_of_nonneg_traces (spatialSobolevTraceSize (D n) (q n))
    (spatialSobolevTraceSize (E n) (q n)) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)).trans (hStep n)
  have hAsize (n : ℕ) : ‖spatialSobolevTraceSize (E n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹ := by
    have h := norm_le_norm_add_of_nonneg_traces (spatialSobolevTraceSize (E n) (q n))
      (spatialSobolevTraceSize (D n) (q n)) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    rw [add_comm] at h
    exact h.trans (hStep n)
  obtain ⟨Jv,hJv,hrv,hvBound⟩ := exists_initial_jets_from_seed_and_old_increments hz τ hτ q hq hqTop hmq
    v hv (fun n w => (hMem n w).1) D (fun n => (hDE n).1) (fun n => (hRep n).1) hVsize
    S hS hS₀ v₀ hv₀ (fun w x => (hLim w x).1)
  obtain ⟨Ja,hJa,hra,haBound⟩ := exists_initial_jets_from_seed_and_old_increments hz τ hτ q hq hqTop hmq
    a ha (fun n w => (hMem n w).2) E (fun n => (hDE n).2) (fun n => (hRep n).2) hAsize
    A hA hA₀ a₀ ha₀ (fun w x => (hLim w x).2)
  have haBase : (Ja [] : Space → ℝ) =ᵐ[volume] fun x => 1+a₀ x-1 := by
    filter_upwards [hra []] with x hx
    change Ja [] x = 1+a₀ x-1
    rw [hx]
    change a₀ x = 1+a₀ x-1
    ring
  obtain ⟨U,G,p,g,hU,hG,hp,hg,hBound⟩ := exists_initial_fourier_of_velocity_sound_budget m hm
    v₀ (fun x => 1+a₀ x) (contDiff_const.add ha₀) hr Jv Ja (hJv m) hJa (hrv []) haBase
  refine ⟨U,G,p,g,hU,hG,hp,hg,?_⟩
  let Bv := ‖spatialSobolevTraceSize S' m‖
  let Ba := ‖spatialSobolevTraceSize A' m‖
  let r := (outerLayerFrequency z 0)⁻¹
  have hr₀ : 0 ≤ r := (inv_pos.mpr (Real.exp_pos _)).le
  have hAll : Real.sqrt (∑ i, ‖G i‖^2)+‖g‖ ≤ (2:ℝ)^m*(Bv+2*r)+L*((2:ℝ)^m*(Ba+2*r)) := by
    let Jv' (w : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (Jv w)
    let Ja' (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (Ja w)
    change ‖spatialSobolevTraceSize Jv' m‖ ≤ (2:ℝ)^m*(Bv+2*r) at hvBound
    change ‖spatialSobolevTraceSize Ja' m‖ ≤ (2:ℝ)^m*(Ba+2*r) at haBound
    have h := add_le_add hvBound (mul_le_mul_of_nonneg_left haBound hL.le)
    apply le_trans _ h
    simpa only [L,Jv',Ja',mul_assoc] using hBound
  apply hAll.trans
  change (2:ℝ)^m*(Bv+2*r)+L*((2:ℝ)^m*(Ba+2*r)) ≤ (2:ℝ)^m*(1+L)*(Bv+Ba+4*r)
  have hBv : 0 ≤ Bv := norm_nonneg _
  have hBa : 0 ≤ Ba := norm_nonneg _
  have h2 : 0 ≤ (2:ℝ)^m := by positivity
  nlinarith only [mul_nonneg h2 (add_nonneg hBa (mul_nonneg zero_le_two hr₀)),
    mul_nonneg (mul_nonneg h2 hL.le) (add_nonneg hBv (mul_nonneg zero_le_two hr₀))]

end ChaplyginBlowup.Acoustic
