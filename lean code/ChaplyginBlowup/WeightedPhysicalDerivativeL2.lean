import ChaplyginBlowup.WeightedPhysicalDerivativeWords
import ChaplyginBlowup.ConjugatingWeightInterpolation

/-! The reciprocal-weight Leibniz formula also keeps the physical
coordinate derivatives in the weighted L² space used by the flow. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

private theorem L2_smul_of_uniform_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Space → ℝ} {z : Space → E} {B : ℝ} (hB : 0 ≤ B)
    (ha : Continuous a) (hCap : ∀ x, ‖a x‖ ≤ B) (hz : MemLp z 2 volume) :
    MemLp (fun x => a x • z x) 2 volume ∧ lpNorm (fun x => a x • z x) 2 volume ≤ B*lpNorm z 2 volume := by
  let _ : ENNReal.HolderTriple ⊤ (2:ℝ≥0∞) 2 := ⟨by simp⟩
  have hMem : MemLp a ⊤ (volume : Measure Space) :=
    memLp_top_of_bound ha.aestronglyMeasurable B (Eventually.of_forall hCap)
  have hm : MemLp (a • z) 2 (volume : Measure Space) := hz.smul (r := 2) hMem
  refine ⟨hm,?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x => a x • z x) (g := z)
    (μ := (volume : Measure Space)) (Eventually.of_forall fun x =>
      (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (hCap x) (norm_nonneg _))) 2
  change eLpNorm (a • z) 2 volume ≤ ENNReal.ofReal B*eLpNorm z 2 volume at h
  change lpNorm (a • z) 2 volume ≤ B*lpNorm z 2 volume
  rw [← toReal_eLpNorm (p := 2) hm.1,← toReal_eLpNorm (p := 2) hz.1]
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB] using h'

private theorem L2_list_sum_of_uniform_bound {E α : Type*} [NormedAddCommGroup E]
    (s : List α) (f : α → Space → E) {B : ℝ}
    (h : ∀ i ∈ s, MemLp (f i) 2 volume ∧ lpNorm (f i) 2 volume ≤ B) :
    MemLp (s.map f).sum 2 volume ∧ lpNorm (s.map f).sum 2 volume ≤ (s.length:ℝ)*B := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have hi := h i List.mem_cons_self
    obtain ⟨hs,hS⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    refine ⟨hi.1.add hs,(lpNorm_add_le hi.1 (by norm_num)).trans ?_⟩
    linarith only [hi.2,hS]

set_option maxHeartbeats 14000000 in
theorem weighted_orderedDerivative_memLp_le_of_weightedRepresentative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R : ℝ} (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (z u : Space → E) (hu : ContDiff ℝ ∞ u)
    (hRep : ∀ x, u x = conjugatingWeight a R x • z x)
    (q : ℕ) (w : List (Fin 3)) (hw : w.length ≤ q) {M : ℝ} (hM : 0 ≤ M)
    (hL2 : ∀ v : List (Fin 3), v.length ≤ q →
      MemLp (orderedDerivative (v.map axis) u) 2 volume ∧
        lpNorm (orderedDerivative (v.map axis) u) 2 volume ≤ M) :
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    MemLp (orderedDerivative (w.map axis) z) 2 μ ∧
      lpNorm (orderedDerivative (w.map axis) z) 2 μ ≤ (2:ℝ)^(q+4*(q+1)^3)*M := by
  intro μ
  let χ := conjugatingWeight a R
  let η (x : Space) := (χ x)⁻¹
  let B : ℝ := (2:ℝ)^(4*(q+1)^3)
  have hχ : ContDiff ℝ ∞ χ := conjugatingWeight_contDiff a R
  have hχ₀ (x : Space) : 0 < χ x := conjugatingWeight_pos a R x
  have hη : ContDiff ℝ ∞ η := hχ.inv (fun x => (hχ₀ x).ne')
  have hz : z = fun x => η x • u x := by
    funext x
    rw [hRep x]
    change z x = (χ x)⁻¹ • (χ x • z x)
    rw [smul_smul,inv_mul_cancel₀ (hχ₀ x).ne',one_smul]
  let P := List (Fin 3) × List (Fin 3)
  let part (p : P) (x : Space) := (χ x*orderedDerivative (p.1.map axis) η x) • orderedDerivative (p.2.map axis) u x
  have hSingle (p : P) (hp : p ∈ derivativePartitions w) :
      MemLp (part p) 2 volume ∧ lpNorm (part p) 2 volume ≤ B*M := by
    have hLen := derivativePartitions_length hp
    have hp₁ : p.1.length ≤ q := by omega
    have hp₂ : p.2.length ≤ q := by omega
    have hCont : Continuous (fun x => χ x*orderedDerivative (p.1.map axis) η x) :=
      hχ.continuous.mul (contDiffOn_univ.mp
        (orderedDerivative_contDiffOn isOpen_univ (p.1.map axis) hη.contDiffOn)).continuous
    have hCap (x : Space) : ‖χ x*orderedDerivative (p.1.map axis) η x‖ ≤ B := by
      rw [norm_mul,Real.norm_of_nonneg (hχ₀ x).le]
      have h := mul_le_mul_of_nonneg_left
        (norm_orderedDerivative_conjugatingWeight_reciprocal_relative_le ha hUpper hR q p.1 hp₁ x) (hχ₀ x).le
      refine h.trans_eq ?_
      change χ x*(B*‖(χ x)⁻¹‖) = B
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hχ₀ x).le),mul_left_comm,mul_inv_cancel₀ (hχ₀ x).ne',mul_one]
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    obtain ⟨h,hN⟩ := L2_smul_of_uniform_bound hB hCont hCap (hL2 p.2 hp₂).1
    exact ⟨h,hN.trans (mul_le_mul_of_nonneg_left (hL2 p.2 hp₂).2 hB)⟩
  have hWord : (fun x => χ x • orderedDerivative (w.map axis) z x) = ((derivativePartitions w).map part).sum := by
    funext x
    rw [hz,orderedDerivative_smul_eq_partitionSum _ hη hu x,derivativePartitions_map,List.map_map]
    generalize derivativePartitions w = s
    induction s with
    | nil => simp
    | cons p s ih =>
      simp only [List.map_cons,List.sum_cons,smul_add,Pi.add_apply] at ⊢
      rw [ih]
      exact congrArg (fun y : E => y+(s.map part).sum x)
        (smul_smul (χ x) (orderedDerivative (p.1.map axis) η x) (orderedDerivative (p.2.map axis) u x))
  obtain ⟨hL,hN⟩ := L2_list_sum_of_uniform_bound (derivativePartitions w) part hSingle
  rw [← hWord] at hL hN
  have hSmooth : Continuous (orderedDerivative (w.map axis) z) := by
    have hzS : ContDiff ℝ ∞ z := hz ▸ hη.smul hu
    exact (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (w.map axis) hzS.contDiffOn)).continuous
  have hEqual := eLpNorm_density_sq (w := χ) hχ.continuous (fun x => (hχ₀ x).le) hSmooth
  have hMem : MemLp (orderedDerivative (w.map axis) z) 2 μ :=
    ⟨hSmooth.aestronglyMeasurable,hEqual.trans_lt hL.eLpNorm_lt_top⟩
  refine ⟨hMem,?_⟩
  rw [← toReal_eLpNorm (p := 2) hMem.1,hEqual,toReal_eLpNorm (p := 2) hL.1]
  refine hN.trans ?_
  rw [derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw)
    (mul_nonneg (by dsimp only [B]; positivity) hM)).trans_eq (by dsimp only [B]; ring)

end ChaplyginBlowup.Acoustic
