import ChaplyginBlowup.AcousticFamilyLimit
import ChaplyginBlowup.AcousticStrongMixedLimit

/-! Pass the bounds for the same physical array to the limit, with
one subsequence for the entire family of observed fields. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic

set_option maxHeartbeats 5000000 in
/-- The strong physical (L^2) approximation of each member passes the
common trace and local-energy estimate to the original array. -/
theorem family_mixed_bound_of_observation_l2_errors {A : Type*} [Fintype A]
    {s T : ℝ} (U : A → Variables ℝ) (V : ℕ → A → Variables ℝ)
    (endpoint : Icc s T → ℝ≥0∞) (obs : ℕ → Icc s T → ℝ≥0∞)
    {R : ℝ≥0∞} (bounds : ℕ → ℝ≥0∞) :
    let τ := (volume : Measure ℝ).restrict (Icc s T)
    let μ := τ.prod (volume : Measure Space)
    (∀ a, (U a).Sobolev τ) → (∀ n a, (V n a).Sobolev τ) →
    (∀ t : Icc s T, Tendsto (fun n => obs n t) atTop (𝓝 (endpoint t))) →
    (∀ a, Tendsto (fun n => eLpNorm ((V n a).p-(U a).p) 2 μ) atTop (𝓝 0)) →
    (∀ a, Tendsto (fun n => eLpNorm ((V n a).q-(U a).q) 2 μ) atTop (𝓝 0)) →
    (∀ a, Tendsto (fun n => eLpNorm ((V n a).radial-(U a).radial) 2 μ) atTop (𝓝 0)) →
    (∀ᶠ n in atTop, (⨆ t : Icc s T, obs n t)+
      localEnergy τ (componentNorm fun a => (V n a).size) ≤ bounds n) →
    Tendsto bounds atTop (𝓝 R) →
    (⨆ t : Icc s T, endpoint t)+localEnergy τ (componentNorm fun a => (U a).size) ≤ R := by
  classical
  intro τ μ hU hV hTrace hp hq hr hBound hR
  have hSub (S : Finset A) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ a ∈ S, ∀ᵐ z ∂μ, Tendsto (fun n => (V (m n) a).size z) atTop (𝓝 ((U a).size z)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,tendsto_id,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨m,hm,hM⟩ := ih
      obtain ⟨k,hk,hK⟩ := exists_acoustic_size_subsequence_ae (U a) (fun n => V (m n) a)
        (hU a) (fun n => hV (m n) a) ((hp a).comp hm) ((hq a).comp hm) ((hr a).comp hm)
      refine ⟨m ∘ k,hm.comp hk,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hK
      · exact (hM b hb).mono fun _ hz => hz.comp hk
  obtain ⟨m,hm,hM⟩ := hSub Finset.univ
  have hEvery : ∀ᵐ z ∂μ, ∀ a, Tendsto (fun n => (V (m n) a).size z) atTop (𝓝 ((U a).size z)) :=
    ae_all_iff.mpr fun a => hM a (Finset.mem_univ a)
  refine family_mixed_bound_of_observation_limit U (fun n => V (m n)) endpoint (fun n => obs (m n))
    (fun n => bounds (m n)) (fun n a => (hV (m n) a).size_meas) (fun t => (hTrace t).comp hm)
    (fun _ => hEvery.filter_mono (ae_mono Measure.restrict_le_self)) (hm.eventually hBound) (hR.comp hm)

end ChaplyginBlowup.Acoustic
