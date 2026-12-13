import ChaplyginBlowup.AcousticFeedbackPerturbation
import ChaplyginBlowup.SoundReciprocalSpatialBound
import ChaplyginBlowup.SoundSpeed

/-! The two identities in the base-flow proof use the material derivatives
divided by the sound speed. The differentiated transport term retains
one power of the amplitude from each factor. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 256 in
theorem orderedDerivative_soundMaterialQuotient_l2 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {μ B R S A : ℝ} (hμ : 0 ≤ μ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (c : Space → ℝ) (v : Space → Space) (f d : Space → E)
    (hc : ContDiff ℝ ∞ c) (hPos : ∀ x, 0 < c x)
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ d)
    (hRecip : ∀ l : List (Fin 3), l.length ≤ m → ∀ x,
      ‖orderedDerivative (l.map axis) (fun y => (c y)⁻¹) x‖ ≤ B)
    (hVel : ∀ l : List (Fin 3), l.length ≤ m → ∀ x,
      ‖orderedDerivative (l.map axis) v x‖ ≤ R*μ)
    (hSpace : ∀ l : List (Fin 3), l.length ≤ m →
      let g := orderedDerivative (l.map axis) (fderiv ℝ f)
      MemLp g 2 (volume : Measure Space) ∧ lpNorm g 2 volume ≤ S*μ)
    (hTime : ∀ l : List (Fin 3), l.length ≤ m →
      let g := orderedDerivative (l.map axis) d
      MemLp g 2 (volume : Measure Space) ∧ lpNorm g 2 volume ≤ A*μ^2)
    (l : List (Fin 3)) (hl : l.length ≤ m) :
    let g := orderedDerivative (l.map axis) (fun x => (c x)⁻¹ • (d x + fderiv ℝ f x (v x)))
    MemLp g 2 (volume : Measure Space) ∧
      lpNorm g 2 volume ≤ ((2:ℝ)^m*B)*(A+(2:ℝ)^m*R*S)*μ^2 := by
  intro g
  letI : NormedAddCommGroup (Space →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Space →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup ((Space →L[ℝ] E) →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ ((Space →L[ℝ] E) →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let V : Space →L[ℝ] (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
  let P : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  have hV : ‖V‖ ≤ 1 := by
    apply opNorm_le_bound V zero_le_one
    intro x
    rw [one_mul]
    apply opNorm_le_bound (V x) (norm_nonneg x)
    intro A
    change ‖A x‖ ≤ ‖x‖*‖A‖
    exact (A.le_opNorm x).trans_eq (mul_comm _ _)
  have hP : ‖P‖ ≤ 1 := opNorm_lsmul_le
  let G (x : Space) := fderiv ℝ f x (v x)
  let H (x : Space) := d x+G x
  let K := A+(2:ℝ)^m*R*S
  have hDx : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hPow (j : List (Fin 3)) (hj : j.length ≤ m) : (2:ℝ)^j.length ≤ (2:ℝ)^m :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  have hVelCost : 0 ≤ ‖V‖*(R*μ) := mul_nonneg V.opNorm_nonneg (mul_nonneg hR hμ)
  have hDiffCost : 0 ≤ S*μ := mul_nonneg hS hμ
  have hInvCost : 0 ≤ ‖P‖*B := mul_nonneg P.opNorm_nonneg hB
  have hG : ContDiff ℝ ∞ G := hDx.clm_apply hv
  have hH : ContDiff ℝ ∞ H := hd.add hG
  have hTransport (j : List (Fin 3)) (hj : j.length ≤ m) :
      let D := orderedDerivative (j.map axis) G
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ ((2:ℝ)^m*R*S)*μ^2 := by
    intro D
    have he := orderedDerivative_boundedSmooth_product
      (K := Space) (E := Space →L[ℝ] E) (F := E)
      V (g := v) hv (f := fderiv ℝ f) hDx (B := R*μ) (N := S*μ) hVel hSpace j hj
    change MemLp D 2 (volume : Measure Space) ∧
      lpNorm D 2 volume ≤ (2:ℝ)^j.length*(‖V‖*(R*μ))*(S*μ) at he
    refine ⟨he.1,he.2.trans ?_⟩
    calc
      _ ≤ (2:ℝ)^m*(‖V‖*(R*μ))*(S*μ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPow j hj) hVelCost) hDiffCost
      _ ≤ (2:ℝ)^m*(R*μ)*(S*μ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (mul_nonneg hR hμ) hV) (by positivity)) hDiffCost
      _ = _ := by ring
  have hMaterial (j : List (Fin 3)) (hj : j.length ≤ m) :
      let D := orderedDerivative (j.map axis) H
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ K*μ^2 := by
    intro D
    let j₀ := orderedDerivative (j.map axis) d
    let j₁ := orderedDerivative (j.map axis) G
    have he : D = j₀+j₁ :=
      funext fun x => orderedDerivative_add isOpen_univ _ hd.contDiffOn hG.contDiffOn (mem_univ x)
    have ha := hTime j hj
    have hb := hTransport j hj
    have hM : MemLp (j₀+j₁) 2 (volume : Measure Space) := ha.1.add hb.1
    have hLP : lpNorm (j₀+j₁) 2 (volume : Measure Space) ≤ lpNorm j₀ 2 volume+lpNorm j₁ 2 volume :=
      lpNorm_add_le (g := j₁) ha.1 (by norm_num)
    rw [he]
    refine ⟨hM,hLP.trans ?_⟩
    exact (add_le_add ha.2 hb.2).trans_eq (by dsimp only [K]; ring)
  have hInv : ContDiff ℝ ∞ (fun x => (c x)⁻¹) := hc.inv fun x => (hPos x).ne'
  have he := orderedDerivative_boundedSmooth_product
    (K := ℝ) (E := E) (F := E)
    P (g := fun x => (c x)⁻¹) hInv (f := H) hH (B := B) (N := K*μ^2) hRecip hMaterial l hl
  change MemLp g 2 (volume : Measure Space) ∧
    lpNorm g 2 volume ≤ (2:ℝ)^l.length*(‖P‖*B)*(K*μ^2) at he
  have hNon : 0 ≤ K*μ^2 := (lpNorm_nonneg (f := orderedDerivative [] H) (p := 2)
    (μ := (volume : Measure Space))).trans (hMaterial [] (by simp)).2
  refine ⟨he.1,he.2.trans ?_⟩
  calc
    _ ≤ (2:ℝ)^m*(‖P‖*B)*(K*μ^2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPow l hl) hInvCost) hNon
    _ ≤ (2:ℝ)^m*B*(K*μ^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hB hP) (by positivity)) hNon
    _ = _ := by dsimp only [K]; ring


theorem soundSpatialDerivatives_eq_materialQuotients {T t : ℝ}
    {v : ℝ → Space → Space} {c : ℝ → Space → ℝ}
    (hEq : SoundEquations v c T) (ht : t ∈ Ico 0 T)
    (hPos : ∀ x, 0 < c t x) (x : Space) :
    gradient (c t) x = (c t x)⁻¹ •
      (derivWithin (fun s => v s x) (Ici 0) t + fderiv ℝ (v t) x (v t x)) ∧
    divergence (v t) x = (c t x)⁻¹ •
      (derivWithin (fun s => c s x) (Ici 0) t + fderiv ℝ (c t) x (v t x)) := by
  have h := hEq t ht x
  constructor
  · rw [h.2, smul_smul, inv_mul_cancel₀ (hPos x).ne', one_smul]
  · rw [h.1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hPos x).ne', one_mul]

end ChaplyginBlowup.Acoustic
