import ChaplyginBlowup.FixedProjectionHighOrderOperators

/-! The spatial derivatives of the solution of a parameter-dependent
coercive equation vary continuously in the same fixed Hilbert space.
This applies to the mass Helmholtz projection on a closed time slab. -/

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.Variational

variable {K I : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [TopologicalSpace I]

local notation "L²" => HilbertSpatialL2 K

omit [CompleteSpace K] in
theorem continuous_spatialWeakCommutator (l : List Space)
    (B : I → List Space → L² →L[ℝ] L²) (u : I → List Space → L²)
    (hB : ∀ j : List Space, j.length ≤ l.length → Continuous (fun t => B t j))
    (hu : ∀ j : List Space, j.length < l.length → Continuous (fun t => u t j)) :
    Continuous (fun t => spatialWeakCommutator (B t) (u t) l) := by
  have hTerm (p : List Space × List Space) (hp : p ∈ commutatorPartitions l) :
      Continuous (fun t => B t p.1 (u t p.2)) := by
    have hlen := derivativePartitions_length (List.mem_filter.mp hp).1
    exact (hB p.1 (by omega)).clm_apply (hu p.2 (commutatorPartitions_right_length hp))
  have hSum (s : List (List Space × List Space))
      (hs : ∀ p ∈ s, p ∈ commutatorPartitions l) :
      Continuous (fun t => (s.map (fun p => B t p.1 (u t p.2))).sum) := by
    induction s with
    | nil => simpa only [List.map_nil,List.sum_nil] using (continuous_const : Continuous (fun _ : I => (0 : L²)))
    | cons p s ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hTerm p (hs p List.mem_cons_self)).add (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)))
  exact hSum (commutatorPartitions l) (fun _ hp => hp)

set_option maxHeartbeats 5500000 in
/-- Coercivity controls the difference directly in the fixed constraint.
Only lower derivatives of the solution enter the parameter-dependent
commutator at each step. -/
theorem fixedProjection_spatialJets_continuous (n : ℕ)
    (W : Submodule ℝ L²) [CompleteSpace W]
    (B : I → List Space → L² →L[ℝ] L²)
    (g u : I → List Space → L²)
    (hB : ∀ l : List Space, l.length ≤ n → Continuous (fun t => B t l))
    (hg : ∀ l : List Space, l.length ≤ n → Continuous (fun t => g t l))
    {κ : ℝ} (hκ : 0 < κ) (hCo : ∀ t, ∀ z ∈ W, κ*‖z‖^2 ≤ ⟪B t [] z,z⟫)
    (hEq : ∀ t (l : List Space), l.length ≤ n →
      u t l ∈ W ∧ W.starProjection (B t [] (u t l)) =
        W.starProjection (g t l-spatialWeakCommutator (B t) (u t) l)) :
    ∀ l : List Space, l.length ≤ n → Continuous (fun t => u t l) := by
  suffices H : ∀ k ≤ n, ∀ l : List Space, l.length = k → Continuous (fun t => u t l) by
    intro l hl
    exact H l.length hl l rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk l hlen
    have hl : l.length ≤ n := by omega
    let R (t : I) := g t l-spatialWeakCommutator (B t) (u t) l
    have hR : Continuous R := (hg l hl).sub (continuous_spatialWeakCommutator l B u
      (fun j hj => hB j (hj.trans hl))
      (fun j hj => ih j.length (hj.trans_eq hlen) (hj.le.trans hl) j rfl))
    refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    let D (t : I) := R t-R s-(B t [] (u s l)-B s [] (u s l))
    have hD : Continuous D := (hR.sub continuous_const).sub
      (((hB [] (Nat.zero_le _)).clm_apply continuous_const).sub continuous_const)
    have hDs : D s = 0 := by simp only [D,sub_self]
    have hDiff (t : I) : κ*‖u t l-u s l‖ ≤ ‖D t‖ := by
      have e₁ := (hEq t l hl).2
      have e₂ := (hEq s l hl).2
      change W.starProjection (B t [] (u t l)) = W.starProjection (R t) at e₁
      change W.starProjection (B s [] (u s l)) = W.starProjection (R s) at e₂
      have hE : W.starProjection (B t [] (u t l-u s l)) = W.starProjection (D t) := by
        simp only [D,map_sub]
        rw [e₁,e₂] <;> abel
      exact (fixedProjection_solution_bound W (B t []) (hCo t)
        (W.sub_mem (hEq t l hl).1 (hEq s l hl).1) hE).trans (W.norm_starProjection_apply_le _)
    have hLim : Tendsto (fun t => ‖D t‖/κ) (𝓝 s) (𝓝 0) := by
      have h : ContinuousAt (fun t => ‖D t‖/κ) s := (hD.norm.div_const κ).continuousAt
      change Tendsto (fun t => ‖D t‖/κ) (𝓝 s) (𝓝 (‖D s‖/κ)) at h
      simpa only [hDs,norm_zero,zero_div] using h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t =>
      (le_div_iff₀ hκ).2 (by simpa only [mul_comm] using hDiff t)) hLim

end ChaplyginBlowup.Variational
