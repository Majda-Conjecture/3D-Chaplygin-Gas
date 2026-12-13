import ChaplyginBlowup.WeakCanonicalPotential
import ChaplyginBlowup.WeakGradientProduct

/-! Applying the physical spatial cutoff to a homogeneous Sobolev
potential preserves the canonical representative and the true weak gradient. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz Newtonian

set_option maxHeartbeats 3000000 in
/-- The original homogeneous potential multiplied by a smooth compact
spatial factor is the canonical potential of its actual product gradient. -/
theorem exists_canonicalPotential_mul_compact {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hK : HasCompactSupport χ)
    (g : gradientSpace (volume : Measure Space)) :
    ∃ h : gradientSpace (volume : Measure Space),
      (h.val : Space → Space) =ᵐ[volume] (fun x => χ x • g.val x+Helmholtz.potentialOf g x • gradient χ x) ∧
      (Helmholtz.potentialOf h : Space → ℝ) =ᵐ[volume] (fun x => χ x*Helmholtz.potentialOf g x) := by
  let u := Helmholtz.potentialOf g
  let U (x : Space) := χ x*u x
  let Q (x : Space) := χ x • g.val x+u x • gradient χ x
  let _ : ENNReal.HolderTriple 3 6 2 := ⟨by
    have h₃ : (3:ℝ≥0) ≠ 0 := by norm_num
    have h₆ : (6:ℝ≥0) ≠ 0 := by norm_num
    have h₂ : (2:ℝ≥0) ≠ 0 := by norm_num
    have h : (3:ℝ≥0)⁻¹+6⁻¹=2⁻¹ := by
      apply NNReal.eq
      push_cast
      norm_num
    simpa only [ENNReal.coe_add,ENNReal.coe_inv h₃,ENNReal.coe_inv h₆,ENNReal.coe_inv h₂,
      ENNReal.coe_ofNat] using congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) h⟩
  let _ : ENNReal.HolderTriple 6 3 2 := ⟨by rw [add_comm]; exact ENNReal.HolderTriple.inv_add_inv_eq_inv (p := 3) (q := 6) (r := 2)⟩
  have hχ₃ : MemLp χ 3 (volume : Measure Space) := hχ.continuous.memLp_of_hasCompactSupport hK
  have hχTop : MemLp χ ⊤ (volume : Measure Space) := hχ.continuous.memLp_of_hasCompactSupport hK
  have hgradK : HasCompactSupport (gradient χ) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by rw [gradient,fderiv_of_notMem_tsupport ℝ hn,map_zero])
  have hgrad₃ : MemLp (gradient χ) 3 (volume : Measure Space) :=
    (smooth_gradient hχ).continuous.memLp_of_hasCompactSupport hgradK
  have hMemU : MemLp U 2 (volume : Measure Space) := (Lp.memLp u).mul' hχ₃
  have hMemQ : MemLp Q 2 (volume : Measure Space) := ((Lp.memLp g.val).smul hχTop).add (hgrad₃.smul (Lp.memLp u))
  let U₂ := hMemU.toLp U
  let Q₂ := hMemQ.toLp Q
  let D (i : Fin 3) := spatialComponent i Q₂
  have hD (i : Fin 3) : IsSpatialWeakDerivative (axis i) U₂ (D i) := by
    intro φ
    rw [spatialTest_lineDeriv_axis_eq,spatialComponent_inner_test,L2.inner_def]
    have hL : (∫ x, ⟪Q₂ x,axis i⟫*φ x) = ∫ x, ⟪Q x,axis i⟫*φ x :=
      integral_congr_ae (hMemQ.coeFn_toLp.mono fun x hx => by
        change Q₂ x = Q x at hx
        change ⟪Q₂ x,axis i⟫*φ x = ⟪Q x,axis i⟫*φ x
        rw [hx])
    have hR : (∫ x, ⟪U₂ x,spatialTestL2 (coordinateTest φ i) x⟫) =
        ∫ x, U x*fderiv ℝ φ x (axis i) := by
      apply integral_congr_ae
      filter_upwards [hMemU.coeFn_toLp,spatialTestL2_ae (coordinateTest φ i)] with x hx hy
      change ⟪U₂ x,spatialTestL2 (coordinateTest φ i) x⟫ = _
      rw [hx,hy,Real.inner_apply]
      rfl
    rw [hL,hR,weak_gradient_product (potentialOf_mem g) hχ φ (axis i),neg_neg]
  obtain ⟨G,hG,hPot⟩ := canonicalPotential_of_spatialWeakDerivatives U₂ D hD
  refine ⟨G,?_,hPot.trans hMemU.coeFn_toLp⟩
  filter_upwards [hG,hMemQ.coeFn_toLp,ae_all_iff.mpr (fun i => spatialComponent_ae i Q₂)] with x hx hq hi
  rw [hx]
  apply PiLp.ext
  intro i
  change D i x = Q x i
  exact (hi i).trans (congrArg (fun w : Space => w i) hq)

end ChaplyginBlowup.Acoustic
