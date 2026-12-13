import ChaplyginBlowup.SoundJetFormula
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Strong convergence of the Cartesian acoustic jets identifies the
spatial derivatives of the Friedrichs limit. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Acoustic

theorem soundSpatialJets_contDiff (Z : List (Fin 3) → Space → AcousticFibre)
    (hZ : ∀ l x, HasFDerivAt (Z l) (soundSpatialDifferential (fun i => Z (i::l) x)) x) :
    ∀ l, ContDiff ℝ ∞ (Z l) := by
  have h (n : ℕ) : ∀ l, ContDiff ℝ n (Z l) := by
    induction n with
    | zero =>
      intro l
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hZ l x).continuousAt)
    | succ n ih =>
      intro l
      rw [Nat.cast_succ]
      refine contDiff_succ_iff_hasFDerivAt.mpr ⟨_,?_,hZ l⟩
      unfold soundSpatialDifferential
      exact ContDiff.sum fun i _ =>
        ((smulRightL ℝ Space AcousticFibre (EuclideanSpace.proj i)).contDiff.comp (ih (i::l)))
  exact fun l => contDiff_infty.mpr (fun n => h n l)

theorem soundSpatialJets_eq_orderedDerivative (Z : List (Fin 3) → Space → AcousticFibre)
    (hZ : ∀ l x, HasFDerivAt (Z l) (soundSpatialDifferential (fun i => Z (i::l) x)) x)
    (l : List (Fin 3)) : Z l = orderedDerivative (l.map axis) (Z []) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [List.map_cons,orderedDerivative,← ih,directional,(hZ l x).fderiv,
      soundSpatialDifferential_axis]

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)

set_option maxHeartbeats 6000000 in
theorem hasFDerivAt_of_uniform_soundSpatialJets {A : Type*} {L : Filter A} [NeBot L]
    (F : A → List (Fin 3) → Cᵇ) (Z : List (Fin 3) → Cᵇ)
    (hLim : ∀ l, Tendsto (fun n => F n l) L (𝓝 (Z l)))
    (hD : ∀ n l x, HasFDerivAt (F n l : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => F n (i::l) x)) x)
    (l : List (Fin 3)) (x : Space) :
    HasFDerivAt (Z l : Space → AcousticFibre) (soundSpatialDifferential (fun i => Z (i::l) x)) x := by
  have hU (j : List (Fin 3)) :
      TendstoUniformly (fun n x => F n j x) (Z j : Space → AcousticFibre) L :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hLim j)
  let Q (i : Fin 3) := smulRightL ℝ Space AcousticFibre (EuclideanSpace.proj i)
  have hSum (s : Finset (Fin 3)) :
      TendstoUniformly (fun n x => ∑ i ∈ s, Q i (F n (i::l) x))
        (fun x => ∑ i ∈ s, Q i (Z (i::l) x)) L := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (tendsto_const_nhds (x := (0 : Space →L[ℝ] AcousticFibre))).tendstoUniformly_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((Q i).uniformContinuous.comp_tendstoUniformly (hU (i::l))).add ih
  exact hasFDerivAt_of_tendstoUniformly (f := fun n => (F n l : Space → AcousticFibre))
    (hSum Finset.univ) (fun n y => hD n l y) (fun y => (hU l).tendsto_at y) x

theorem hasFDerivAt_soundJet_of_uniform_limit {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (F : ℕ → List (Fin 3) → C(I,Cᵇ)) (Z : List (Fin 3) → C(I,Cᵇ))
    (hF : ∀ l, Tendsto (fun n => F n l) atTop (𝓝 (Z l)))
    (hSpace : ∀ n l t x, HasFDerivAt (F n l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => F n (i::l) t x)) x)
    (l : List (Fin 3)) (t : I) (x : Space) :
    HasFDerivAt (Z l t : Space → AcousticFibre)
      (soundSpatialDifferential (fun i => Z (i::l) t x)) x :=
  hasFDerivAt_of_uniform_soundSpatialJets (fun n j => F n j t) (fun j => Z j t)
    (fun j => ((ContinuousMap.evalCLM ℝ t).continuous.tendsto (Z j)).comp (hF j))
    (fun n j y => hSpace n j t y) l x

end ChaplyginBlowup.Acoustic
