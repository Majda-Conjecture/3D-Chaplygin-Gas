import ChaplyginBlowup.FixedProjectionOperatorRegularity
import ChaplyginBlowup.SpatialWeakOperator
import ChaplyginBlowup.SpatialWeakCommutator

/-! Finite-order regularity of a true coercive projected spatial equation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 7000000 in
/-- The constrained solution acquires all the prescribed weak directions
through order (n), with the exactly differentiated equation and estimate. -/
theorem exists_fixedProjection_spatialWeakDerivatives_of_commutators (n : ℕ)
    (W : Submodule ℝ (HilbertSpatialL2 K)) [CompleteSpace W]
    (hComm : ∀ d (u : HilbertSpatialL2 K), W.starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d (W.starProjection u))
    (B : List Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (hDiff : ∀ l : List Space, l.length < n → ∀ e : Space,
      ∃ D : ℝ, 0 ≤ D ∧
        (∀ h ∈ Ioc (0 : ℝ) 1, ∀ u : HilbertSpatialL2 K,
          ‖spatialDifferenceCommutator e h (B l) u‖ ≤ D * ‖u‖) ∧
        ∀ u : HilbertSpatialL2 K, Tendsto
          (fun i => spatialDifferenceCommutator e (differenceStep i) (B l) u) atTop (𝓝 (B (e :: l) u)))
    {κ : ℝ} (hκ : 0 < κ) (hco : ∀ z ∈ W, κ * ‖z‖ ^ 2 ≤ ⟪B [] z,z⟫)
    (g : List Space → HilbertSpatialL2 K) (hg : HasSpatialWeakDerivativesTo n g)
    {y : HilbertSpatialL2 K} (hy : y ∈ W)
    (hEq : W.starProjection (B [] y) = W.starProjection (g [])) :
    ∃ u : List Space → HilbertSpatialL2 K, u [] = y ∧ HasSpatialWeakDerivativesTo n u ∧
      ∀ l : List Space, l.length ≤ n →
        let G := g l - spatialWeakCommutator B u l
        u l ∈ W ∧ W.starProjection (B [] (u l)) = W.starProjection G ∧
          κ * ‖u l‖ ≤ ‖W.starProjection G‖ := by
  let P := W.starProjection
  have hDeriv {k : ℕ} (hk : k < n) (u : List Space → HilbertSpatialL2 K)
      (hu : HasSpatialWeakDerivativesTo k u) (e : Space) (l : List Space) (hl : l.length ≤ k) :
      IsSpatialWeakDerivative e (spatialWeakCommutator B u l)
        (spatialWeakCommutator B u (e :: l) - B [e] (u l)) := by
    apply spatialWeakCommutator_has_derivative B u e l
    intro p hp
    have hpD := derivativePartitions_length (List.mem_filter.mp hp).1
    have hp₂ := commutatorPartitions_right_length hp
    have hp₁ : p.1.length < n := by omega
    obtain ⟨D,hD,hBound,hLim⟩ := hDiff p.1 hp₁ e
    rw [add_comm]
    exact IsSpatialWeakDerivative.operator_of_commutator (B p.1) (B (e :: p.1))
      (hu p.2 e (hp₂.trans_le hl)) (hLim (u p.2))
  have hBuild (k : ℕ) (hk : k ≤ n) :
      ∃ u : List Space → HilbertSpatialL2 K, u [] = y ∧ HasSpatialWeakDerivativesTo k u ∧
        ∀ l : List Space, l.length ≤ k →
          u l ∈ W ∧ P (B [] (u l)) = P (g l - spatialWeakCommutator B u l) := by
    induction k with
    | zero =>
      refine ⟨fun _ => y,rfl,fun l _ hl => (Nat.not_lt_zero l.length hl).elim,?_⟩
      intro l hl
      have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      subst l
      rw [spatialWeakCommutator_nil,sub_zero]
      exact ⟨hy,hEq⟩
    | succ k ih =>
      have hkn : k < n := hk
      obtain ⟨u,hu₀,hu,hEqU⟩ := ih hkn.le
      have hNext (l : List Space) (e : Space) (hl : l.length = k) :
          ∃ w : HilbertSpatialL2 K, IsSpatialWeakDerivative e (u l) w ∧ w ∈ W ∧
            P (B [] w) = P (g (e :: l) - spatialWeakCommutator B u (e :: l)) := by
        let C := spatialWeakCommutator B u
        have hRhs := (hg l e (by omega)).sub (hDeriv hkn u hu e l hl.le)
        obtain ⟨D,hD,hBound,hLim⟩ := hDiff [] (Nat.zero_lt_of_lt hkn) e
        obtain ⟨w,hw,hwW,hwEq,_⟩ := exists_fixedProjection_spatialWeakDerivative_of_commutator W hComm
          (B []) (B [e]) hκ hco e (hEqU l hl.le).1 (hEqU l hl.le).2 hRhs
          (mul_nonneg hD (norm_nonneg (u l))) (fun h hh => hBound h hh (u l)) (hLim (u l))
        refine ⟨w,hw,hwW,?_⟩
        have hwEq' : P (B [] w) =
            P (g (e :: l) - (C (e :: l) - B [e] (u l)) - B [e] (u l)) := hwEq
        rw [show g (e :: l) - (C (e :: l) - B [e] (u l)) - B [e] (u l) =
          g (e :: l) - C (e :: l) by abel] at hwEq'
        exact hwEq'
      choose v hv using hNext
      let u' : List Space → HilbertSpatialL2 K
        | [] => u []
        | e :: l => if h : l.length = k then v l e h else u (e :: l)
      have hOld (l : List Space) (hl : l.length ≤ k) : u' l = u l := by
        cases l with
        | nil => rfl
        | cons e l =>
          change (if h : l.length = k then v l e h else u (e :: l)) = u (e :: l)
          simp only [List.length_cons] at hl
          exact dif_neg (by omega)
      have hNew (l : List Space) (e : Space) (hl : l.length = k) : u' (e :: l) = v l e hl := dif_pos hl
      have hWeak : HasSpatialWeakDerivativesTo (k + 1) u' := by
        intro l e hl
        by_cases he : l.length = k
        · rw [hOld l he.le,hNew l e he]
          exact (hv l e he).1
        · have hlt : l.length < k := by omega
          rw [hOld l hlt.le,hOld (e :: l) (by simp only [List.length_cons]; omega)]
          exact hu l e hlt
      refine ⟨u',hu₀,hWeak,?_⟩
      intro l hl
      have hc : spatialWeakCommutator B u' l = spatialWeakCommutator B u l :=
        spatialWeakCommutator_congr B l (fun s hs => hOld s (by omega))
      rw [hc]
      by_cases he : l.length ≤ k
      · rw [hOld l he]
        exact hEqU l he
      · cases l with
        | nil => exact (he (Nat.zero_le k)).elim
        | cons e l =>
          have hlen : l.length = k := by simp only [List.length_cons] at hl he; omega
          rw [hNew l e hlen]
          exact (hv l e hlen).2
  obtain ⟨u,h₀,hu,hEqU⟩ := hBuild n le_rfl
  refine ⟨u,h₀,hu,fun l hl => ?_⟩
  obtain ⟨hmem,he⟩ := hEqU l hl
  refine ⟨hmem,he,?_⟩
  apply fixedProjection_solution_bound W (B []) hco hmem he

end ChaplyginBlowup.Variational
