import ChaplyginBlowup.OrderedWordClmProductWeight

/-! The measured cost of one time-derivative step of the transverse
equation. Every summand is the product of the actual indicated time
jets. The comparison factor is frozen at the physical time. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.DerivativeWeight

variable {D E V X ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]

set_option maxHeartbeats 18000000 in
theorem memLp_and_lpNorm_transverseTimeStep_le_weight
    {ν : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p) {O : Set D} (hO : IsOpen O)
    (label : X → D) (hLabel : Continuous label) (hIn : ∀ x, label x ∈ O)
    (d : ι → D) (n : ℕ) (q : ℝ) (B : ℕ → D → E →L[ℝ] V) (W : ℕ → D → E) (G w : D → V)
    (hB : ∀ j ≤ n, ContDiffOn ℝ ∞ (B j) O) (hW : ∀ j ≤ n, ContDiffOn ℝ ∞ (W j) O)
    (hG : ContDiffOn ℝ ∞ G O)
    (hEq : EqOn w (fun x => G x + ∑ j ∈ range (n+1), (n.choose j:ℝ) • B j x (W (n-j) x)) O)
    {a R F : ℝ} (C H : ℕ → ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hC : ∀ j ≤ n, 0 ≤ C j) (hH : ∀ j ≤ n, 0 ≤ H j)
    (hCoeff : ∀ j ≤ n, ∀ m x, ‖orderedWordJet d (B j) (label x) m‖ ≤ C j*weight m a R) :
    let WJ (u : D → E) (m : ℕ) (x : X) := q • orderedWordJet d u (label x) m
    let J (u : D → V) (m : ℕ) (x : X) := q • orderedWordJet d u (label x) m
    (∀ j ≤ n, ∀ m, MemLp (WJ (W j) m) p ν ∧ lpNorm (WJ (W j) m) p ν ≤ H j*weight m a R) →
    (∀ m, MemLp (J G m) p ν ∧ lpNorm (J G m) p ν ≤ F*weight m a R) →
    ∀ m, MemLp (J w m) p ν ∧ lpNorm (J w m) p ν ≤
      (F + ∑ j ∈ range (n+1), (n.choose j:ℝ)*(3*C j*H (n-j)))*weight m a R := by
  intro WJ J hBudget hForce m
  let S := range (n+1)
  let P (j : ℕ) (x : D) : V := B j x (W (n-j) x)
  let Fⱼ (j : ℕ) (x : D) := (n.choose j:ℝ) • P j x
  have hjn (j : ℕ) (hj : j ∈ S) : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hP (j : ℕ) (hj : j ∈ S) : ContDiffOn ℝ ∞ (P j) O :=
    (hB j (hjn j hj)).clm_apply (hW (n-j) (Nat.sub_le _ _))
  have hFⱼ (j : ℕ) (hj : j ∈ S) : ContDiffOn ℝ ∞ (Fⱼ j) O := (hP j hj).const_smul _
  have hSum : ContDiffOn ℝ ∞ (fun x => ∑ j ∈ S, Fⱼ j x) O := ContDiffOn.sum hFⱼ
  have hMeas (j : ℕ) (hj : j ∈ S) : AEStronglyMeasurable (J (P j) m) ν := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → ι => V)).symm
    have hWord (v : Fin m → ι) : Continuous (fun x => orderedDerivative (List.ofFn (d ∘ v)) (P j) (label x)) :=
      (orderedDerivative_contDiffOn hO _ (hP j hj)).continuousOn.comp_continuous hLabel hIn
    exact ((L.continuous.comp (continuous_pi hWord)).const_smul q).aestronglyMeasurable
  have hPBound (j : ℕ) (hj : j ∈ S) : MemLp (J (P j) m) p ν ∧
      lpNorm (J (P j) m) p ν ≤ (3*C j*H (n-j))*weight m a R := by
    have hB₀ (x : X) : ‖B j (label x)‖ ≤ C j := by
      simpa [orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2,weight] using hCoeff j (hjn j hj) 0 x
    have h := memLp_and_lpNorm_smul_orderedWordJet_clm_apply_le_weight hp hO label hIn d
      (B j) (W (n-j)) q (hB j (hjn j hj)) (hW _ (Nat.sub_le _ _))
      ha (hC j (hjn j hj)) (hH _ (Nat.sub_le _ _)) hR hR hB₀ (fun k _ => hCoeff j (hjn j hj) k)
      (hBudget _ (Nat.sub_le _ _)) m (hMeas j hj)
    simpa only [max_self] using h
  have hJet (x : X) : J w m x = J G m x + ∑ j ∈ S, (n.choose j:ℝ) • J (P j) m x := by
    have hArray : orderedWordJet d w (label x) m = orderedWordJet d G (label x) m +
        ∑ j ∈ S, (n.choose j:ℝ) • orderedWordJet d (P j) (label x) m := by
      apply PiLp.ext
      intro v
      let ds := List.ofFn (d ∘ v)
      let ev : FiniteL2Array (Fin m → ι) V →L[ℝ] V := PiLp.proj 2 (fun _ : Fin m → ι => V) v
      change orderedDerivative ds w (label x) = orderedDerivative ds G (label x) +
        ev (∑ j ∈ S, (n.choose j:ℝ) • orderedWordJet d (P j) (label x) m)
      rw [orderedDerivative_congr hO ds hEq (hIn x),orderedDerivative_add hO ds hG hSum (hIn x)]
      apply congrArg (fun y : V => orderedDerivative ds G (label x)+y)
      rw [orderedDerivative_finset_sum hO ds S Fⱼ hFⱼ (hIn x),map_sum]
      apply sum_congr rfl
      intro j hj
      let M := (n.choose j:ℝ) • ContinuousLinearMap.id ℝ V
      have hMap := orderedDerivative_map hO ds M (hP j hj) (hIn x)
      rw [map_smul]
      exact hMap
    simp only [J,hArray,smul_add,smul_sum,smul_comm q]
  let Aⱼ (j : ℕ) := (n.choose j:ℝ) • J (P j) m
  have hJetEq : J w m = J G m + ∑ j ∈ S, Aⱼ j := funext fun x => by
    simpa only [Pi.add_apply,Finset.sum_apply,Aⱼ,Pi.smul_apply] using hJet x
  have hMem (j : ℕ) (hj : j ∈ S) : MemLp (Aⱼ j) p ν := (hPBound j hj).1.const_smul _
  rw [hJetEq]
  refine ⟨(hForce m).1.add (memLp_finsetSum' _ hMem),(lpNorm_add_le (hForce m).1 hp).trans ?_⟩
  rw [add_mul,Finset.sum_mul]
  refine add_le_add (hForce m).2 ((lpNorm_sum_le hMem hp).trans (sum_le_sum fun j hj => ?_))
  change lpNorm ((n.choose j:ℝ) • J (P j) m) p ν ≤ ((n.choose j:ℝ)*(3*C j*H (n-j)))*weight m a R
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hPBound j hj).2 (Nat.cast_nonneg _)

end ChaplyginBlowup.DerivativeWeight
