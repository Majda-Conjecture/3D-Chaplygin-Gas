import ChaplyginBlowup.SoundStrongJetLimit
import ChaplyginBlowup.SpatialTranslationAverage

/-! Strong limits of true coordinate jets have the same weak derivative relations. -/

noncomputable section

open Set Filter
open scoped Topology RealInnerProductSpace InnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem isSpatialWeakDerivative_of_tendsto {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (e : Space)
    {u du : ℕ → HilbertSpatialL2 E} {v dv : HilbertSpatialL2 E}
    (hu : Tendsto u atTop (𝓝 v)) (hdu : Tendsto du atTop (𝓝 dv))
    (h : ∀ n, IsSpatialWeakDerivative e (u n) (du n)) :
    IsSpatialWeakDerivative e v dv := by
  intro φ
  have hA : Continuous (fun z : HilbertSpatialL2 E => ⟪z,spatialTestL2 φ⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hB : Continuous (fun z : HilbertSpatialL2 E =>
      -⟪z,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫_ℝ) :=
    (continuous_id.inner continuous_const).neg
  have he : (fun n => ⟪du n,spatialTestL2 φ⟫_ℝ) =
      fun n => -⟪u n,spatialTestL2 (TestFunction.lineDerivCLM ℝ e φ)⟫_ℝ :=
    funext fun n => h n φ
  have hD : Tendsto (fun n => ⟪du n,spatialTestL2 φ⟫_ℝ) atTop (𝓝 ⟪dv,spatialTestL2 φ⟫_ℝ) :=
    (hA.tendsto dv).comp hdu
  rw [he] at hD
  exact tendsto_nhds_unique hD ((hB.tendsto v).comp hu)

set_option maxHeartbeats 5000000 in
theorem exists_continuous_spatialJet_limit_of_base {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : ℕ → List (Fin 3) → C(I,HilbertSpatialL2 E))
    (hDeriv : ∀ n t j i, IsSpatialWeakDerivative (axis i) (U n j t) (U n (i::j) t))
    (hBound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖U n j‖ ≤ C)
    (hBase : CauchySeq (fun n => U n [])) :
    ∃ V : List (Fin 3) → C(I,HilbertSpatialL2 E),
      (∀ j, Tendsto (fun n => U n j) atTop (𝓝 (V j))) ∧
      ∀ t j i, IsSpatialWeakDerivative (axis i) (V j t) (V (i::j) t) := by
  have hEx (j : List (Fin 3)) : ∃ V : C(I,HilbertSpatialL2 E), Tendsto (fun n => U n j) atTop (𝓝 V) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_base_and_bounded_spatialJets U hDeriv hBound hBase j)
  choose V hV using hEx
  have hVal (j : List (Fin 3)) (t : I) : Tendsto (fun n => U n j t) atTop (𝓝 (V j t)) :=
    ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (V j)).comp (hV j)
  exact ⟨V,hV,fun t j i =>
    isSpatialWeakDerivative_of_tendsto (axis i) (hVal j t) (hVal (i::j) t) (fun n => hDeriv n t j i)⟩

set_option maxHeartbeats 3700000 in
theorem exists_continuous_spatialJet_limit {I E : Type*} [TopologicalSpace I] [CompactSpace I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : ℕ → List (Fin 3) → C(I,HilbertSpatialL2 E))
    (hDeriv : ∀ n t j i, IsSpatialWeakDerivative (axis i) (U n j t) (U n (i::j) t))
    (hBound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖U n j‖ ≤ C)
    (hBase : CauchySeq (fun n => U n [])) (t₀ : I) (u₀ : List (Fin 3) → HilbertSpatialL2 E)
    (hInit : ∀ n j, U n j t₀ = spatialMollifier n (u₀ j)) :
    ∃ V : List (Fin 3) → C(I,HilbertSpatialL2 E),
      (∀ j, Tendsto (fun n => U n j) atTop (𝓝 (V j))) ∧
      (∀ j, V j t₀ = u₀ j) ∧
      ∀ t j i, IsSpatialWeakDerivative (axis i) (V j t) (V (i::j) t) := by
  obtain ⟨V,hV,hWeak⟩ := exists_continuous_spatialJet_limit_of_base U hDeriv hBound hBase
  refine ⟨V,hV,fun j => ?_,hWeak⟩
  have hVal := ((ContinuousMap.evalCLM ℝ t₀).continuous.tendsto (V j)).comp (hV j)
  have hDonor : Tendsto (fun n => U n j t₀) atTop (𝓝 (u₀ j)) :=
    (spatialMollifier_tendsto (u₀ j)).congr' (Eventually.of_forall fun n => (hInit n j).symm)
  exact tendsto_nhds_unique hVal hDonor

end ChaplyginBlowup.Acoustic
