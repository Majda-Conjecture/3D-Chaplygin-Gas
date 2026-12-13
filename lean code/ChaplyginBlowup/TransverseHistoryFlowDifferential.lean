import ChaplyginBlowup.TransverseHistoryPhysicalAmplitude
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The historical transverse amplitude lives in the transported image
of the fixed initial perpendicular plane, with the actual inverse
transpose giving its normal. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 14500000 in
theorem exists_transverseHistoryAmplitude_of_flowDifferential
    {T K Kf L : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-K*(T/Real.pi)^2)
    (F : ℝ → Space ≃L[ℝ] Space) (A H : ℝ → Space →L[ℝ] Space)
    (R : P₂ →ₗᵢ[ℝ] Space) (m₀ : Space) (hm₀ : m₀ ≠ 0)
    (hR : Set.range R = {x : Space | ⟪m₀,x⟫ = 0})
    (hF₁ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (F s).toContinuousLinearMap)
      ((A t).comp (F t).toContinuousLinearMap) t)
    (hF₂ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (A s).comp (F s).toContinuousLinearMap)
      (-((H t).comp (F t).toContinuousLinearMap)) t)
    (hA : ContinuousOn A (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hAmax : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ L)
    (hHmax : ∀ t ∈ Icc 0 T, ∀ y : Space, ⟪H t y,y⟫ ≤ K*‖y‖^2)
    (hFinv : ∀ t ∈ Icc 0 T, ‖(F t).symm.toContinuousLinearMap‖ ≤ Kf)
    (f : Trace T Space) (w₀ : P₂) :
    let m (t : ℝ) := (F t).symm.toContinuousLinearMap.adjoint m₀
    (∀ t : Icc (0:ℝ) T, ⟪m t,f t⟫ = 0) →
    ∃ W : Trace T P₂, totalTimeIntegral hT.le (traceToLp hT.le W) = T • w₀ ∧
      let k (t : ℝ) := F t (R (traceExtension hT.le W t))
      ∀ t : Icc (0:ℝ) T, ⟪m t,k t⟫ = 0 ∧
        HasDerivWithinAt k (amplitudeRhs (A t) (m t) (k t)+f t) (Icc 0 T) t := by
  intro m hf
  let J (t : ℝ) := (F t).toContinuousLinearMap
  let Lc := (compL ℝ P₂ Space Space).flip R.toContinuousLinearMap
  let Q (t : ℝ) := Lc (J t)
  let Q₁ (t : ℝ) := (A t).comp (Q t)
  let Q₂ (t : ℝ) := -((H t).comp (Q t))
  have hQ₁ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt Q (Q₁ t) t := by
    exact Lc.hasFDerivAt.comp_hasDerivAt t (hF₁ t ht)
  have hQ₂ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt Q₁ (Q₂ t) t := by
    have h := Lc.hasFDerivAt.comp_hasDerivAt t (hF₂ t ht)
    have hFun : (Lc ∘ fun s => (A s).comp (F s).toContinuousLinearMap) = Q₁ := funext fun _ => rfl
    rw [hFun,map_neg] at h
    exact h
  have hQcont : ContinuousOn Q (Icc 0 T) := fun t ht => (hQ₁ t ht).continuousAt.continuousWithinAt
  have hQ₂Cont : ContinuousOn Q₂ (Icc 0 T) := (hH.clm_comp hQcont).neg
  have hPair (t : ℝ) (y : Space) : ⟪m t,y⟫ = ⟪m₀,(F t).symm y⟫ := by
    change ⟪(F t).symm.toContinuousLinearMap.adjoint m₀,y⟫ = _
    rw [adjoint_inner_left]
    rfl
  have hm (t : ℝ) : m t ≠ 0 := by
    intro hz
    have h := hPair t (F t m₀)
    rw [hz,inner_zero_left,ContinuousLinearEquiv.symm_apply_apply,real_inner_self_eq_norm_sq] at h
    have he := h.symm
    rw [pow_eq_zero_iff (by decide),norm_eq_zero] at he
    exact hm₀ he
  have hRange (t : ℝ) : Set.range (Q t) = {y : Space | ⟪m t,y⟫ = 0} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      change ⟪m t,F t (R z)⟫ = 0
      rw [hPair,ContinuousLinearEquiv.symm_apply_apply]
      have hz : R z ∈ Set.range R := ⟨z,rfl⟩
      rw [hR] at hz
      exact hz
    · intro hy
      change ⟪m t,y⟫ = 0 at hy
      rw [hPair] at hy
      have hz : (F t).symm y ∈ Set.range R := hR.symm ▸ hy
      obtain ⟨z,hz⟩ := hz
      refine ⟨z,?_⟩
      change F t (R z) = y
      rw [hz,ContinuousLinearEquiv.apply_symm_apply]
  have hFibre (t : ℝ) (ht : t ∈ Icc 0 T) (y : P₂) : ‖y‖ ≤ Kf*‖Q t y‖ := by
    rw [← R.norm_map y, ← (F t).symm_apply_apply (R y)]
    exact (F t).symm.toContinuousLinearMap.le_of_opNorm_le (hFinv t ht) (Q t y)
  obtain ⟨W,hW,hRate⟩ := exists_transverseForcedHistory_of_physicalCoefficients hT hK hKf hL hGap
    Q Q₁ Q₂ A H hQ₁ hQ₂ hQ₂Cont hA hH (fun _ _ => rfl) (fun _ _ => rfl) hAmax hHmax hFibre f w₀
  refine ⟨W,hW,?_⟩
  intro k t
  have hUnit : IsUnit (gramOperator (Q t)) := by
    apply gramOperator_isUnit _ (inv_pos.mpr hKf)
    intro y
    rw [inv_mul_le_iff₀ hKf]
    exact hFibre t t.property y
  exact transverseHistory_amplitude_hasDerivWithinAt hT.le Q Q₁ A m f W t
    (hQ₁ t t.property) rfl (hm t) (hRange t) (hf t) hUnit (hRate t)

end ChaplyginBlowup.Ray
