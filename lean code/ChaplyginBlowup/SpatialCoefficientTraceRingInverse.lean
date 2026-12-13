import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Bounded continuous spatial traces are preserved by matrix inversion
as long as the actual inverse has a uniform zeroth-order bound. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

private theorem ringInverse_sub_eq {R : Type*} [Ring R] {A B : R}
    (hA : IsUnit A) (hB : IsUnit B) :
    Ring.inverse A-Ring.inverse B = Ring.inverse A*(B-A)*Ring.inverse B := by
  symm
  calc
    _ = Ring.inverse A*(B*Ring.inverse B)-(Ring.inverse A*A)*Ring.inverse B := by
      rw [mul_sub,sub_mul,mul_assoc (Ring.inverse A) B]
    _ = _ := by rw [Ring.mul_inverse_cancel _ hB,Ring.inverse_mul_cancel _ hA,mul_one,one_mul]

set_option maxHeartbeats 18000000 in
theorem HasContinuousBoundedSpatialDerivativesTo.ringInverse {T K : ℝ} (n : ℕ)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {F : Icc (0:ℝ) T → Space → R}
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (hUnit : ∀ t x, IsUnit (F t x)) (hK : 0 ≤ K)
    (hBound : ∀ t x, ‖Ring.inverse (F t x)‖ ≤ K)
    (hWords : HasContinuousBoundedSpatialDerivativesTo n F) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t x => Ring.inverse (F t x)) := by
  let G (t : Icc (0:ℝ) T) (x : Space) := Ring.inverse (F t x)
  have hG (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (G t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨u,hu⟩ := hUnit t x
    have h := contDiffAt_ringInverse ℝ (n := ∞) u
    rw [hu] at h
    exact h.comp x (hF t).contDiffAt
  have h₀ : ∃ Z : Icc (0:ℝ) T → (Space →ᵇ R), Continuous Z ∧ ∀ t x, Z t x = G t x := by
    obtain ⟨A,hA,hARep⟩ := hWords [] (by simp)
    have hAField (t : Icc (0:ℝ) T) x : A t x = F t x := hARep t x
    let B (t : Icc (0:ℝ) T) :=
      BoundedContinuousFunction.ofNormedAddCommGroup (G t) (hG t).continuous K (hBound t)
    refine ⟨B,continuous_iff_continuousAt.mpr ?_,fun _ _ => rfl⟩
    intro t
    have hLip (s : Icc (0:ℝ) T) : ‖B s-B t‖ ≤ K^2*‖A s-A t‖ := by
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro x
      change ‖G s x-G t x‖ ≤ _
      have hDiff : ‖F t x-F s x‖ ≤ ‖A s-A t‖ := by
        rw [norm_sub_rev,← hAField s x,← hAField t x]
        exact (A s-A t).norm_coe_le_norm x
      have hEq : G s x-G t x = G s x*(F t x-F s x)*G t x :=
        ringInverse_sub_eq (hUnit s x) (hUnit t x)
      rw [hEq]
      calc
        _ ≤ (‖G s x‖*‖F t x-F s x‖)*‖G t x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (K*‖A s-A t‖)*K :=
          mul_le_mul (mul_le_mul (hBound s x) hDiff (norm_nonneg _) hK)
            (hBound t x) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
        _ = _ := by ring
    let M (s : Icc (0:ℝ) T) := K^2*‖A s-A t‖
    have hM : ContinuousAt M t := (continuous_const.mul (hA.sub continuous_const).norm).continuousAt
    have hM₀ : M t = 0 := by simp [M]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hM ε hε
    refine ⟨δ,hδ,fun s hs => ?_⟩
    have hNear' := hNear hs
    have hM' : 0 ≤ M s := by dsimp only [M]; positivity
    rw [hM₀,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hM'] at hNear'
    rw [dist_eq_norm]
    exact (hLip s).trans_lt hNear'
  induction n with
  | zero =>
    intro l hl
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact h₀
  | succ n ih =>
    intro l hl
    cases l with
    | nil => exact h₀
    | cons d ds =>
      have hInv : HasContinuousBoundedSpatialDerivativesTo n G :=
        ih (fun w hw => hWords w (hw.trans (Nat.le_succ _)))
      let D (t : Icc (0:ℝ) T) := directional d (F t)
      have hDS (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (D t) :=
        contDiffOn_univ.mp (directional_contDiffOn isOpen_univ d (hF t).contDiffOn)
      have hD : HasContinuousBoundedSpatialDerivativesTo n D :=
        (hWords.fderiv hF).map (ContinuousLinearMap.apply ℝ R d) (fun t => (hF t).fderiv_right (by simp))
      let L := ContinuousLinearMap.mul ℝ R
      have hProd := (hInv.bilinear L hD hG hDS).bilinear L hInv
        (fun t => (hG t).mul (hDS t)) hG
      have hTrace := hProd.map (-(ContinuousLinearMap.id ℝ R)) (fun t => ((hG t).mul (hDS t)).mul (hG t))
      have hEq (t : Icc (0:ℝ) T) x : -(G t x*D t x*G t x) = directional d (G t) x := by
        obtain ⟨u,hu⟩ := hUnit t x
        have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
        rw [hu] at h
        have h' := (h.comp x ((hF t).differentiable (by simp) x).hasFDerivAt).fderiv
        have ha := congrArg (fun K : Space →L[ℝ] R => K d) h'
        change directional d (G t) x = -((↑u⁻¹ : R)*D t x*↑u⁻¹) at ha
        have hInvU : G t x = (↑u⁻¹ : R) := by change Ring.inverse (F t x) = _; rw [← hu,Ring.inverse_unit]
        simpa only [hInvU] using ha.symm
      have hDirection : HasContinuousBoundedSpatialDerivativesTo n (fun t => directional d (G t)) := by
        change HasContinuousBoundedSpatialDerivativesTo n (fun t x => (-(ContinuousLinearMap.id ℝ R)) (L (L (G t x) (D t x)) (G t x))) at hTrace
        have hMap (t : Icc (0:ℝ) T) x :
            (-(ContinuousLinearMap.id ℝ R)) (L (L (G t x) (D t x)) (G t x)) = directional d (G t) x :=
          hEq t x
        simpa only [hMap] using hTrace
      obtain ⟨Z,hZ,hZRep⟩ := hDirection ds (by simpa only [List.length_cons] using Nat.le_of_succ_le_succ hl)
      exact ⟨Z,hZ,fun t x => (hZRep t x).trans
        (orderedDerivative_directional isOpen_univ ds d (hG t).contDiffOn (mem_univ x))⟩

end ChaplyginBlowup.Acoustic
