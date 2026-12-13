import ChaplyginBlowup.SpatialPhaseGraphFastDerivative

/-! The first angular derivative in a finite physical phase sum carries
no inverse frequency. Every other spatial derivative retains one. -/

noncomputable section
open Finset ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 4000000 in
theorem finite_phaseGraph_spatial_gradient_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {freq B M : ℝ} (hf : 1 ≤ freq)
    (V : ℕ → Space × ℝ → E) {φ : Space → ℝ} (x : Space)
    (hφ : DifferentiableAt ℝ φ x) (phase : ‖fderiv ℝ φ x‖ ≤ M)
    (terms : ∀ i ∈ Finset.Icc 1 N, DifferentiableAt ℝ (V i) (x,freq*φ x) ∧
      ‖fderiv ℝ (V i) (x,freq*φ x)‖ ≤ B) :
    let Z (y : Space) := ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (y,freq*φ y)
    let D := fderiv ℝ (V 1) (x,freq*φ x)
    let fast := (fderiv ℝ φ x).smulRight (D (0,1))
    ‖fderiv ℝ Z x-fast‖ ≤ (B+((Finset.Icc 2 N).card:ℝ)*(B*(1+M)))*freq⁻¹ := by
  classical
  intro Z D fast
  let G (y : Space) := (y,freq*φ y)
  let m := fderiv ℝ φ x
  let J := (ContinuousLinearMap.id ℝ Space).prod (freq • m)
  let Q (i : ℕ) := fderiv ℝ (V i) (G x)
  have graph : HasFDerivAt G J x := (hasFDerivAt_id x).prodMk (hφ.hasFDerivAt.const_smul freq)
  have price := zero_lt_one.trans_le hf
  have hM := (norm_nonneg _).trans phase
  have one : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  have hB := (norm_nonneg _).trans (terms 1 one).2
  have jet (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      HasFDerivAt (fun y => (freq⁻¹)^i • V i (G y)) ((freq⁻¹)^i • (Q i).comp J) x :=
    (((terms i hi).1.hasFDerivAt.comp x graph).const_smul ((freq⁻¹)^i))
  have total : HasFDerivAt Z (∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • (Q i).comp J) x := HasFDerivAt.fun_sum jet
  have boundJ : ‖J‖ ≤ freq*(1+M) := by
    rw [show ‖J‖ = max ‖ContinuousLinearMap.id ℝ Space‖ ‖freq • m‖ from opNorm_prod _ _]
    apply max_le
    · exact norm_id_le.trans (one_le_mul_of_one_le_of_one_le hf (le_add_of_nonneg_right hM))
    · rw [norm_smul,Real.norm_of_nonneg price.le]
      exact mul_le_mul_of_nonneg_left (phase.trans (le_add_of_nonneg_left zero_le_one)) price.le
  let I := Finset.Icc 2 N
  have includeTail (i : ℕ) (hi : i ∈ I) : i ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨one_le_two.trans (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩
  have tailTerm (i : ℕ) (hi : i ∈ I) : ‖(freq⁻¹)^i • (Q i).comp J‖ ≤ (B*(1+M))*freq⁻¹ := by
    have inverse := (inv_le_one₀ price).mpr hf
    have power : (freq⁻¹)^i ≤ (freq⁻¹)^2 := pow_le_pow_of_le_one (inv_nonneg.mpr price.le) inverse (Finset.mem_Icc.mp hi).1
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr price.le) _)]
    calc
      _ ≤ (freq⁻¹)^2*(B*(freq*(1+M))) := mul_le_mul power
        ((opNorm_comp_le _ _).trans (mul_le_mul (terms i (includeTail i hi)).2 boundJ (norm_nonneg _) hB))
        (norm_nonneg _) (sq_nonneg _)
      _ = _ := by field_simp [price.ne']
  have tail : ‖∑ i ∈ I, (freq⁻¹)^i • (Q i).comp J‖ ≤ ((I.card:ℝ)*(B*(1+M)))*freq⁻¹ := calc
    _ ≤ ∑ i ∈ I, ‖(freq⁻¹)^i • (Q i).comp J‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ I, (B*(1+M))*freq⁻¹ := Finset.sum_le_sum tailTerm
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  let slow := freq⁻¹ • D.comp (inl ℝ Space ℝ)
  have slowBound : ‖slow‖ ≤ B*freq⁻¹ := by
    change ‖freq⁻¹ • D.comp (inl ℝ Space ℝ)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr price.le)]
    exact (mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one ..)).trans (terms 1 one).2))
      (inv_nonneg.mpr price.le)).trans_eq (mul_comm _ _)
  have split := fderiv_spatial_phaseGraph_split freq x (terms 1 one).1 hφ
  have firstGraph : HasFDerivAt (fun y => V 1 (y,freq*φ y)) ((Q 1).comp J) x := (terms 1 one).1.hasFDerivAt.comp x graph
  rw [firstGraph.fderiv] at split
  have first : freq⁻¹ • (Q 1).comp J = slow+fast := by
    rw [split,smul_add,smul_smul,inv_mul_cancel₀ price.ne',one_smul]
  have levels : Finset.Icc 1 N = insert 1 I := by ext i; simp only [I,Finset.mem_Icc,Finset.mem_insert]; omega
  rw [total.fderiv,levels,Finset.sum_insert (by simp [I,Finset.mem_Icc]),pow_one,first]
  rw [show slow+fast+∑ i ∈ I, (freq⁻¹)^i • (Q i).comp J-fast = slow+∑ i ∈ I, (freq⁻¹)^i • (Q i).comp J by abel]
  exact (norm_add_le _ _).trans ((add_le_add slowBound tail).trans_eq (add_mul _ _ _).symm)

end ChaplyginBlowup.Acoustic
