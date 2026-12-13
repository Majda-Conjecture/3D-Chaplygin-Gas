import ChaplyginBlowup.SymmetricSlabWeakExistence
import ChaplyginBlowup.TimeWeakForcedEvolutionLimit

/-! Passing one differentiated Friedrichs equation to the original weak
Cauchy equation, in the full symmetric energy space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem isWeakEvolution_of_weak_regularised_top {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T K) {u g : ℕ → ℝ → L²}
    (huC : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hu : ∀ n t, t ∈ Icc 0 T → HasDerivAt (u n) (S.regularised ⊤ n t (u n t) + g n t) t)
    (F : ℕ → TimeL2 T L²) (hF : ∀ n, (F n : ℝ → L²) =ᵐ[timeMeasure T] g n)
    {l : Filter ℕ} [l.NeBot] (hle : l ≤ atTop) {y f : TimeL2 T L²} {C : ℝ}
    (hB : ∀ n, ‖continuousTimeL2 (huC n)‖ ≤ C)
    (hU : ∀ z : TimeL2 T L², Tendsto (fun n => ⟪continuousTimeL2 (huC n),z⟫) l (𝓝 ⟪y,z⟫))
    (hFW : ∀ z : TimeL2 T L², Tendsto (fun n => ⟪F n,z⟫) l (𝓝 ⟪f,z⟫))
    {x : L²} (hx : Tendsto (fun n => u n 0) atTop (𝓝 x)) : S.IsWeakEvolution ⊤ x f y := by
  refine ⟨(mem_timeSubspace_iff _ _).mpr (Eventually.of_forall fun _ => Submodule.mem_top),?_⟩
  intro φ φ' dφ hφ hφ' hφT hφW hφD hφDC
  obtain ⟨a,ha,hAdj⟩ := S.exists_regularisedAdjoint_timeL2_limit ⊤
    (fun _ _ => by simp only [Submodule.starProjection_top,id_apply])
    φ dφ (fun t ht => (hφ t ht).continuousAt.continuousWithinAt) hφW hφD hφDC
  exact ⟨a,ha,regularisedEvolution_test_limit_of_weakSource hT huC (S.regularised_continuousOn ⊤)
    hu F hF hle hB hU hFW hx hφ hφ' hφT hAdj⟩

end ChaplyginBlowup.SymmetricSlabCoefficients
