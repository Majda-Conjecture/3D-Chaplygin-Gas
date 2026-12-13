import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform spatial traces are stable under composition with a smoothly
time-dependent displacement of the identity. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction NNReal
namespace ChaplyginBlowup.Acoustic

universe u

private theorem continuous_comp_spatialDisplacement {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Icc (0:ℝ) T → Space → Space}
    (hX : ∀ t, Continuous (X t))
    (F : Icc (0:ℝ) T → (Space →ᵇ E)) (hF : Continuous F)
    (D : Icc (0:ℝ) T → (Space →ᵇ Space)) (hD : Continuous D)
    (hDX : ∀ t x, D t x = X t x-x)
    (hLip : ∀ t, ∃ K : ℝ≥0, LipschitzWith K (F t : Space → E)) :
    ∃ G : Icc (0:ℝ) T → (Space →ᵇ E), Continuous G ∧ ∀ t x, G t x = F t (X t x) := by
  let G (t : Icc (0:ℝ) T) := (F t).compContinuous ⟨X t,hX t⟩
  refine ⟨G,continuous_iff_continuousAt.mpr ?_,fun _ _ => rfl⟩
  intro t
  obtain ⟨K,hKt⟩ := hLip t
  let M (s : Icc (0:ℝ) T) := ‖F s-F t‖+(K:ℝ)*‖D s-D t‖
  have hM : Continuous M :=
    ((hF.sub continuous_const).norm).add (continuous_const.mul ((hD.sub continuous_const).norm))
  have hM₀ : M t = 0 := by simp [M]
  have hBound (s : Icc (0:ℝ) T) : ‖G s-G t‖ ≤ M s := by
    apply (BoundedContinuousFunction.norm_le (by dsimp only [M]; positivity)).mpr
    intro x
    change ‖F s (X s x)-F t (X t x)‖ ≤ M s
    have hFst : ‖F s (X s x)-F t (X s x)‖ ≤ ‖F s-F t‖ :=
      (F s-F t).norm_coe_le_norm (X s x)
    have hDXst : ‖X s x-X t x‖ ≤ ‖D s-D t‖ := by
      have h := (D s-D t).norm_coe_le_norm x
      change ‖D s x-D t x‖ ≤ _ at h
      rw [hDX,hDX,sub_sub_sub_cancel_right] at h
      exact h
    have hComp : ‖F t (X s x)-F t (X t x)‖ ≤ (K:ℝ)*‖X s x-X t x‖ := by
      simpa only [dist_eq_norm] using hKt.dist_le_mul (X s x) (X t x)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F t (X s x)) _).trans
      (add_le_add hFst (hComp.trans (mul_le_mul_of_nonneg_left hDXst K.coe_nonneg)))
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hMt : ContinuousAt M t := hM.continuousAt
  obtain ⟨δ,hδ,hSmall⟩ := Metric.continuousAt_iff.mp hMt ε hε
  refine ⟨δ,hδ,fun s hs => ?_⟩
  rw [dist_eq_norm]
  have hMs : 0 ≤ M s := by dsimp only [M]; positivity
  have hNear := hSmall hs
  rw [hM₀,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hMs] at hNear
  exact (hBound s).trans_lt hNear

theorem HasContinuousBoundedSpatialDerivativesTo.fderiv_of_displacement {T : ℝ} {n : ℕ}
    {X : Icc (0:ℝ) T → Space → Space} (hX : ∀ t, ContDiff ℝ ∞ (X t))
    (hDX : HasContinuousBoundedSpatialDerivativesTo (n+1) (fun t x => X t x-x)) :
    HasContinuousBoundedSpatialDerivativesTo n (fun t => _root_.fderiv ℝ (X t)) := by
  have hXid (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => X t x-x) := (hX t).sub contDiff_id
  have hA := hDX.fderiv hXid
  have h := hA.add (HasContinuousBoundedSpatialDerivativesTo.const (T := T) (n := n)
    (ContinuousLinearMap.id ℝ Space))
    (fun t => (hXid t).fderiv_right (by simp)) (fun _ => contDiff_const)
  have hId (t : Icc (0:ℝ) T) x :
      _root_.fderiv ℝ (fun y => X t y-y) x + ContinuousLinearMap.id ℝ Space = _root_.fderiv ℝ (X t) x := by
    change _root_.fderiv ℝ (fun y => X t y-_root_.id y) x+ContinuousLinearMap.id ℝ Space = _
    rw [fderiv_fun_sub ((hX t).differentiable (by simp) x) differentiableAt_id,fderiv_id,sub_add_cancel]
  simpa only [hId] using h

set_option maxHeartbeats 20000000 in
theorem HasContinuousBoundedSpatialDerivativesTo.comp_of_displacement {T : ℝ} (n : ℕ)
    {X : Icc (0:ℝ) T → Space → Space} (hX : ∀ t, ContDiff ℝ ∞ (X t))
    (hDX : HasContinuousBoundedSpatialDerivativesTo n (fun t x => X t x-x)) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Icc (0:ℝ) T → Space → E),
      (∀ t, ContDiff ℝ ∞ (f t)) → HasContinuousBoundedSpatialDerivativesTo (n+1) f →
      HasContinuousBoundedSpatialDerivativesTo n (fun t x => f t (X t x)) := by
  have hBase {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Icc (0:ℝ) T → Space → E) (hf : ∀ t, ContDiff ℝ ∞ (f t))
      (hF₁ : HasContinuousBoundedSpatialDerivativesTo 1 f)
      (hD₀ : HasContinuousBoundedSpatialDerivativesTo 0 (fun t x => X t x-x)) :
      ∃ G : Icc (0:ℝ) T → (Space →ᵇ E), Continuous G ∧ ∀ t x, G t x = f t (X t x) := by
    obtain ⟨F,hF,hFc⟩ := hF₁ [] (by simp)
    obtain ⟨D,hD,hDc⟩ := hD₀ [] (by simp)
    obtain ⟨Df,_,hDf⟩ := (hF₁.fderiv hf) [] (by simp)
    have hLip (t : Icc (0:ℝ) T) : ∃ K : ℝ≥0, LipschitzWith K (F t : Space → E) := by
      have hEq : (F t : Space → E) = f t := funext (hFc t)
      rw [hEq]
      refine ⟨‖Df t‖₊,lipschitzWith_of_nnnorm_fderiv_le ((hf t).differentiable (by simp)) ?_⟩
      intro x
      apply NNReal.coe_le_coe.mp
      change ‖_root_.fderiv ℝ (f t) x‖ ≤ ‖Df t‖
      exact ((congrArg norm (hDf t x)).symm.le.trans ((Df t).norm_coe_le_norm x))
    obtain ⟨G,hG,hGRep⟩ := continuous_comp_spatialDisplacement (fun t => (hX t).continuous)
      F hF D hD hDc hLip
    exact ⟨G,hG,fun t x => (hGRep t x).trans (hFc t (X t x))⟩
  induction n with
  | zero =>
    intro E _ _ f hf hF l hl
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact hBase f hf hF hDX
  | succ n ih =>
    intro E _ _ f hf hF l hl
    cases l with
    | nil =>
      exact hBase f hf (fun w hw => hF w (hw.trans (by omega))) (fun w hw => hDX w (hw.trans (by omega)))
    | cons d ds =>
      let J (t : Icc (0:ℝ) T) := _root_.fderiv ℝ (X t)
      let F (t : Icc (0:ℝ) T) := _root_.fderiv ℝ (f t)
      let U (t : Icc (0:ℝ) T) (x : Space) := F t (X t x)
      let g (t : Icc (0:ℝ) T) (x : Space) := f t (X t x)
      have hFs (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (F t) := (hf t).fderiv_right (by simp)
      have hU : HasContinuousBoundedSpatialDerivativesTo n U :=
        ih (fun w hw => hDX w (hw.trans (Nat.le_succ _))) F hFs (hF.fderiv hf)
      have hD : HasContinuousBoundedSpatialDerivativesTo n J := by
        exact HasContinuousBoundedSpatialDerivativesTo.fderiv_of_displacement hX hDX
      let L := ContinuousLinearMap.compL ℝ Space Space E
      have hProd := hU.bilinear L hD (fun t => (hFs t).comp (hX t)) (fun t => (hX t).fderiv_right (by simp))
      have hChain (t : Icc (0:ℝ) T) x : L (U t x) (J t x) = _root_.fderiv ℝ (g t) x := by
        symm
        exact (((hf t).differentiable (by simp) (X t x)).hasFDerivAt.comp x
          ((hX t).differentiable (by simp) x).hasFDerivAt).fderiv
      have hG : HasContinuousBoundedSpatialDerivativesTo n (fun t => _root_.fderiv ℝ (g t)) :=
        by simpa only [hChain] using hProd
      let probe := ContinuousLinearMap.apply ℝ E d
      have hgS (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (g t) := (hf t).comp (hX t)
      have hEval := hG.map probe (fun t => (hgS t).fderiv_right (by simp))
      obtain ⟨A,hA,hARep⟩ := hEval ds (by simpa only [List.length_cons] using Nat.le_of_succ_le_succ hl)
      exact ⟨A,hA,fun t x => (hARep t x).trans
        (orderedDerivative_directional isOpen_univ ds d (hgS t).contDiffOn (mem_univ x))⟩

end ChaplyginBlowup.Acoustic
