import ChaplyginBlowup.ConjugatingWeightReciprocalRelative

/-! Move the spatial weight past the actual physical derivative words
without paying a power of the frequency or changing the representative. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 11500000 in
theorem weighted_orderedDerivative_le_of_weightedRepresentative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (z u : Space → E) (hu : ContDiff ℝ ∞ u)
    (hRep : ∀ x, u x = conjugatingWeight a R x • z x)
    (q : ℕ) (w : List (Fin 3)) (hw : w.length ≤ q) (x : Space) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ v : List (Fin 3), v.length ≤ q → ‖orderedDerivative (v.map axis) u x‖ ≤ M) :
    conjugatingWeight a R x*‖orderedDerivative (w.map axis) z x‖ ≤ (2:ℝ)^(q+4*(q+1)^3)*M := by
  let χ := conjugatingWeight a R
  let η (y : Space) := (χ y)⁻¹
  have hχ₀ (y : Space) : 0 < χ y := conjugatingWeight_pos a R y
  have hη : ContDiff ℝ ∞ η := (conjugatingWeight_contDiff a R).inv (fun y => (hχ₀ y).ne')
  have hZ : z = (fun y => η y • u y) := by
    funext y
    rw [hRep y]
    change z y = (χ y)⁻¹ • (χ y • z y)
    rw [smul_smul,inv_mul_cancel₀ (hχ₀ y).ne',one_smul]
  have hWord : orderedDerivative (w.map axis) z x =
      ((derivativePartitions (w.map axis)).map fun p =>
        orderedDerivative p.1 η x • orderedDerivative p.2 u x).sum := by
    rw [hZ]
    exact orderedDerivative_smul_eq_partitionSum _ hη hu x
  let A := (2:ℝ)^(4*(q+1)^3)*‖η x‖*M
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hM
  have hSingle (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ derivativePartitions w) :
      ‖orderedDerivative (p.1.map axis) η x • orderedDerivative (p.2.map axis) u x‖ ≤ A := by
    have hLen := derivativePartitions_length hp
    rw [norm_smul]
    exact mul_le_mul (norm_orderedDerivative_conjugatingWeight_reciprocal_relative_le ha ha' hR q p.1 (by omega) x)
      (hBound p.2 (by omega)) (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  have hSum (L : List E) (hL : ∀ y ∈ L, ‖y‖ ≤ A) : ‖L.sum‖ ≤ (L.length:ℝ)*A := by
    induction L with
    | nil => simp
    | cons v L ih =>
      rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_add_le _ _).trans
        ((add_le_add (hL v List.mem_cons_self) (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))).trans_eq
          (add_comm _ _))
  have hS := hSum ((derivativePartitions (w.map axis)).map fun p =>
      orderedDerivative p.1 η x • orderedDerivative p.2 u x) (by
    intro y hy
    rw [derivativePartitions_map,List.map_map] at hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact hSingle p hp)
  simp only [List.length_map,derivativePartitions_card,Nat.cast_pow,Nat.cast_ofNat] at hS
  rw [hWord]
  have he : χ x*‖η x‖ = 1 := by
    change χ x*‖(χ x)⁻¹‖ = 1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hχ₀ x).le)]
    exact mul_inv_cancel₀ (hχ₀ x).ne'
  calc
    _ ≤ χ x*((2:ℝ)^w.length*A) := mul_le_mul_of_nonneg_left hS (hχ₀ x).le
    _ ≤ χ x*((2:ℝ)^q*A) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) hA) (hχ₀ x).le
    _ = (2:ℝ)^(q+4*(q+1)^3)*M := by
      rw [pow_add]
      change χ x*((2:ℝ)^q*((2:ℝ)^(4*(q+1)^3)*‖η x‖*M)) = _
      calc
        _ = (χ x*‖η x‖)*((2:ℝ)^q*(2:ℝ)^(4*(q+1)^3)*M) := by ring
        _ = _ := by rw [he,one_mul]

end ChaplyginBlowup.Acoustic
