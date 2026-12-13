import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.CoherentSpatialTraceJets

/-! The bounded finite-order arrays of the same base trace give one array of
spatial derivatives. The genuine weak derivative relation identifies every overlap. -/

noncomputable section

open Set MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 5600000 in
/-- The derivative arrays at all finite orders have one common realization.
At any given order it agrees with the original array up to that order. -/
theorem exists_allOrderSpatialTrace_of_common_base {T : ℝ} {b : ℕ}
    (U : Trace T (HilbertSpatialL2 K))
    (A : (m : ℕ) → b ≤ m → List Space → Trace T (HilbertSpatialL2 K))
    (hA : ∀ m h t, HasSpatialWeakDerivativesTo m (fun w => A m h w t))
    (hBase : ∀ m h, A m h [] = U) :
    ∃ Z : List Space → Trace T (HilbertSpatialL2 K),
      Z [] = U ∧ (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) ∧
      ∀ m (h : b ≤ m) w, w.length ≤ m → Z w = A m h w := by
  let agree (w : List Space) (u : Trace T (HilbertSpatialL2 K)) :=
    ∀ m (h : b ≤ m), w.length ≤ m → u = A m h w
  have hFinite (n : ℕ) :
      ∃ V : List Space → Trace T (HilbertSpatialL2 K), V [] = U ∧
        (∀ t, HasSpatialWeakDerivativesTo n (fun w => V w t)) ∧
        ∀ l, l.length ≤ n → agree l (V l) := by
    let N := max b n
    let hN : b ≤ N := le_max_left _ _
    have hLower : n ≤ N := le_max_right _ _
    refine ⟨A N hN,hBase N hN,fun t l e hl => hA N hN t l e (hl.trans_le hLower),?_⟩
    intro l hl m hm hlm
    apply ContinuousMap.ext
    intro t
    exact (hA N hN t).eq_of_base (hA m hm t)
      (congrArg (fun z : Trace T (HilbertSpatialL2 K) => z t) ((hBase N hN).trans (hBase m hm).symm))
      l (hl.trans hLower) hlm
  obtain ⟨Z,hBaseZ,hDerivZ,hAgree⟩ := exists_coherent_spatialTraceJets U agree hFinite
  exact ⟨Z,hBaseZ,fun _ t l e _ => hDerivZ t l e,fun m hm l hl => hAgree l m hm hl⟩

omit [InnerProductSpace ℝ K] [CompleteSpace K] in
/-- The Fourier Sobolev norm at order `m` uses only the identified words
up to length `m`. -/
theorem spatialSobolevTraceSize_congr_of_eq_words {T : ℝ} {m : ℕ}
    {U V : List Space → Trace T (HilbertSpatialL2 K)}
    (h : ∀ w, w.length ≤ m → U w = V w) :
    spatialSobolevTraceSize U m = spatialSobolevTraceSize V m := by
  apply ContinuousMap.ext
  intro t
  change Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
      ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis) t‖^2) =
    Real.sqrt (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
      ∑ I : Fin k → Fin 3, ‖V ((List.ofFn I).map axis) t‖^2)
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  rw [h ((List.ofFn I).map axis) (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

end ChaplyginBlowup.Acoustic
