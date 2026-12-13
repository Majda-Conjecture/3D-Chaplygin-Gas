import ChaplyginBlowup.FixedProjectionHighOrderOperators

/-! Differentiate a fixed projected equation when only its zeroth- and
first-order coefficients act on every L² field. Higher commutator terms act
on the indicated derivatives of the actual solution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def spatialProductCommutator (B : List Space → HilbertSpatialL2 K → HilbertSpatialL2 K)
    (u : List Space → HilbertSpatialL2 K) (l : List Space) : HilbertSpatialL2 K :=
  ((commutatorPartitions l).map fun p => B p.1 (u p.2)).sum

omit [CompleteSpace K] in
theorem spatialProductCommutator_nil (B : List Space → HilbertSpatialL2 K → HilbertSpatialL2 K)
    (u : List Space → HilbertSpatialL2 K) : spatialProductCommutator B u [] = 0 := rfl

omit [CompleteSpace K] in
theorem spatialProductCommutator_congr (B : List Space → HilbertSpatialL2 K → HilbertSpatialL2 K)
    {u w : List Space → HilbertSpatialL2 K} (l : List Space)
    (he : ∀ j : List Space, j.length < l.length → u j = w j) :
    spatialProductCommutator B u l = spatialProductCommutator B w l := by
  unfold spatialProductCommutator
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [he p.2 (commutatorPartitions_right_length hp)]

omit [CompleteSpace K] in
private theorem IsSpatialWeakDerivative.list_sum {D : Type*} (e : Space)
    (l : List D) (u w : D → HilbertSpatialL2 K)
    (h : ∀ p ∈ l, IsSpatialWeakDerivative e (u p) (w p)) :
    IsSpatialWeakDerivative e (l.map u).sum (l.map w).sum := by
  induction l with
  | nil =>
    intro φ
    simp
  | cons a l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h a List.mem_cons_self).add (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem splitProductPartitionSum {D E : Type*} [AddCommMonoid E]
    (l : List D) (b : D → Bool) (w : D → E) :
    (l.map w).sum = ((l.filter b).map w).sum + ((l.filter (fun i => !b i)).map w).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases h : b i <;> simp [h, ih, add_assoc, add_left_comm]

set_option maxHeartbeats 2000000 in
/-- Differentiating the commutator leaves only derivatives of the solution
already available through the current order. -/
theorem spatialProductCommutator_has_derivative
    (B : List Space → HilbertSpatialL2 K → HilbertSpatialL2 K)
    (u : List Space → HilbertSpatialL2 K) (e : Space) (l : List Space)
    (h : ∀ p ∈ commutatorPartitions l,
      IsSpatialWeakDerivative e (B p.1 (u p.2)) (B (e :: p.1) (u p.2) + B p.1 (u (e :: p.2)))) :
    IsSpatialWeakDerivative e (spatialProductCommutator B u l)
      (spatialProductCommutator B u (e :: l) - B [e] (u l)) := by
  let L := commutatorPartitions l
  let P (p : List Space × List Space) := B (e :: p.1) (u p.2)
  let Q (p : List Space × List Space) := B p.1 (u (e :: p.2))
  have hSum : (L.map (fun p => P p + Q p)).sum = (L.map P).sum + (L.map Q).sum := by
    induction L with
    | nil => simp
    | cons p l ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  have hList : commutatorPartitions (e :: l) =
      (derivativePartitions l).map (fun p => (e :: p.1, p.2)) ++
        L.map (fun p => (p.1, e :: p.2)) := by
    simp [commutatorPartitions, derivativePartitions,List.filter_map,Function.comp_def,L]
  have hFull : ((derivativePartitions l).map P).sum = B [e] (u l) + (L.map P).sum := by
    rw [splitProductPartitionSum _ (fun p => p.1.isEmpty) P,derivativePartitions_empty_left]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,P,L,commutatorPartitions]
  have hJoin : spatialProductCommutator B u (e :: l) - B [e] (u l) =
      (L.map (fun p => P p + Q p)).sum := by
    rw [spatialProductCommutator,hList,List.map_append,List.sum_append,List.map_map,List.map_map]
    change ((derivativePartitions l).map P).sum + (L.map Q).sum - B [e] (u l) = _
    rw [hFull,hSum]
    abel
  rw [hJoin]
  exact IsSpatialWeakDerivative.list_sum e L _ _ h

namespace Variational

open Acoustic

set_option maxHeartbeats 7000000 in
/-- The constrained solution acquires all the prescribed weak directions
through order (n), with the exactly differentiated equation and estimate. -/
theorem exists_fixedProjection_spatialWeakDerivatives_of_local_products (n : ℕ)
    (W : Submodule ℝ (HilbertSpatialL2 K)) [CompleteSpace W]
    (hComm : ∀ d (u : HilbertSpatialL2 K), W.starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d (W.starProjection u))
    (B : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (D : Space → HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    (C : List Space → HilbertSpatialL2 K → HilbertSpatialL2 K)
    (hC₁ : ∀ e u, C [e] u = D e u)
    (hDiff : ∀ e : Space, ∃ M : ℝ, 0 ≤ M ∧
      (∀ h ∈ Ioc (0 : ℝ) 1, ∀ u : HilbertSpatialL2 K,
        ‖spatialDifferenceCommutator e h B u‖ ≤ M * ‖u‖) ∧
      ∀ u : HilbertSpatialL2 K, Tendsto
        (fun i => spatialDifferenceCommutator e (differenceStep i) B u) atTop (𝓝 (D e u)))
    (hProduct : ∀ k < n, ∀ u : List Space → HilbertSpatialL2 K,
      HasSpatialWeakDerivativesTo k u → ∀ e l, l.length ≤ k → ∀ p ∈ commutatorPartitions l,
      IsSpatialWeakDerivative e (C p.1 (u p.2))
        (C (e :: p.1) (u p.2) + C p.1 (u (e :: p.2))))
    {κ : ℝ} (hκ : 0 < κ) (hco : ∀ z ∈ W, κ * ‖z‖ ^ 2 ≤ ⟪B z,z⟫)
    (g : List Space → HilbertSpatialL2 K) (hg : HasSpatialWeakDerivativesTo n g)
    {y : HilbertSpatialL2 K} (hy : y ∈ W)
    (hEq : W.starProjection (B y) = W.starProjection (g [])) :
    ∃ u : List Space → HilbertSpatialL2 K, u [] = y ∧ HasSpatialWeakDerivativesTo n u ∧
      ∀ l : List Space, l.length ≤ n →
        let G := g l - spatialProductCommutator C u l
        u l ∈ W ∧ W.starProjection (B (u l)) = W.starProjection G ∧
          κ * ‖u l‖ ≤ ‖W.starProjection G‖ := by
  let P := W.starProjection
  have hDeriv {k : ℕ} (hk : k < n) (u : List Space → HilbertSpatialL2 K)
      (hu : HasSpatialWeakDerivativesTo k u) (e : Space) (l : List Space) (hl : l.length ≤ k) :
      IsSpatialWeakDerivative e (spatialProductCommutator C u l)
        (spatialProductCommutator C u (e :: l) - D e (u l)) := by
    rw [← hC₁ e (u l)]
    exact spatialProductCommutator_has_derivative C u e l (hProduct k hk u hu e l hl)
  have hBuild (k : ℕ) (hk : k ≤ n) :
      ∃ u : List Space → HilbertSpatialL2 K, u [] = y ∧ HasSpatialWeakDerivativesTo k u ∧
        ∀ l : List Space, l.length ≤ k →
          u l ∈ W ∧ P (B (u l)) = P (g l - spatialProductCommutator C u l) := by
    induction k with
    | zero =>
      refine ⟨fun _ => y,rfl,fun l _ hl => (Nat.not_lt_zero l.length hl).elim,?_⟩
      intro l hl
      have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      subst l
      rw [spatialProductCommutator_nil,sub_zero]
      exact ⟨hy,hEq⟩
    | succ k ih =>
      have hkn : k < n := hk
      obtain ⟨u,hu₀,hu,hEqU⟩ := ih hkn.le
      have hNext (l : List Space) (e : Space) (hl : l.length = k) :
          ∃ w : HilbertSpatialL2 K, IsSpatialWeakDerivative e (u l) w ∧ w ∈ W ∧
            P (B w) = P (g (e :: l) - spatialProductCommutator C u (e :: l)) := by
        let R := spatialProductCommutator C u
        have hRhs := (hg l e (by omega)).sub (hDeriv hkn u hu e l hl.le)
        obtain ⟨M,hM,hBound,hLim⟩ := hDiff e
        obtain ⟨w,hw,hwW,hwEq,_⟩ := exists_fixedProjection_spatialWeakDerivative_of_commutator W hComm
          B (D e) hκ hco e (hEqU l hl.le).1 (hEqU l hl.le).2 hRhs
          (mul_nonneg hM (norm_nonneg (u l))) (fun h hh => hBound h hh (u l)) (hLim (u l))
        refine ⟨w,hw,hwW,?_⟩
        have hwEq' : P (B w) =
            P (g (e :: l) - (R (e :: l) - D e (u l)) - D e (u l)) := hwEq
        rw [show g (e :: l) - (R (e :: l) - D e (u l)) - D e (u l) =
          g (e :: l) - R (e :: l) by abel] at hwEq'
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
      have hc : spatialProductCommutator C u' l = spatialProductCommutator C u l :=
        spatialProductCommutator_congr C l (fun s hs => hOld s (by omega))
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
  apply fixedProjection_solution_bound W B hco hmem he

end Variational
end ChaplyginBlowup
