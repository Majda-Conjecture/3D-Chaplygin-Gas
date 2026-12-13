import ChaplyginBlowup.L2OperatorFieldLimits
import ChaplyginBlowup.PiolaJacobiInverseOperator
import ChaplyginBlowup.SlabL2Slices
import ChaplyginBlowup.UnweightedMassVariational

/-! The actual time L² mass-gradient operator for the bounded density.
The finite differentiated equations are supplied separately by the same weak projection. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 18000000 in
/-- Construct the pressure projection of every actual time L² input using
one linear operator and identify its original weighted equation on time slices. -/
theorem exists_acousticFinite_timeMassProjection {T κ : ℝ} (hκ : 0 < κ) (ρ : ℝ → Space → ℝ)
    (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hρSlab : MemLp (fun z : SpaceTime => densityOperator (ρ z.1) z.2) ∞
      ((timeMeasure T).prod (volume : Measure Space)))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x) :
    ∃ Q : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2,
      ‖Q‖ ≤ κ⁻¹*‖boundedL2Multiplier hρSlab‖ ∧
      ∀ f : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T,
        let W := gradientSpace (volume : Measure Space)
        let A := spatialCoefficientL2 (densityOperator_memLp (hρ t))
        Q f t ∈ W ∧ W.starProjection (A (Q f t)) = W.starProjection (A (f t)) := by
  let E := slabL2Slices T
  let B := boundedL2Multiplier hρSlab
  let M := E.toLinearIsometry.toContinuousLinearMap.comp (B.comp E.symm.toLinearIsometry.toContinuousLinearMap)
  have hMNorm : ‖M‖ ≤ ‖B‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖E (B (E.symm u))‖ ≤ ‖B‖*‖u‖
    rw [E.norm_map,← E.symm.norm_map u]
    exact B.le_opNorm _
  have hM (u : TimeL2 T SpatialL2) :
      ∀ᵐ t ∂timeMeasure T, M u t = spatialCoefficientL2 (densityOperator_memLp (hρ t)) (u t) := by
    let g := E.symm u
    let z := B g
    have hu : E g = u := E.apply_symm_apply u
    have hg := slabL2Slices_ae g
    rw [hu] at hg
    have hPoint : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E z t x = densityOperator (ρ t) x (u t x) := by
      filter_upwards [slabL2Slices_ae z,Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae hρSlab g),hg]
        with t hz hb hu
      filter_upwards [hz,hb,hu] with x hz hb hu
      change E z t x = z (t,x) at hz
      change z (t,x) = densityOperator (ρ t) x (g (t,x)) at hb
      exact hz.trans (hb.trans (congrArg (densityOperator (ρ t) x) hu.symm))
    filter_upwards [hPoint] with t ht
    apply Lp.ext
    filter_upwards [ht,spatialCoefficientL2_ae (densityOperator_memLp (hρ t)) (u t)] with x hx hy
    exact hx.trans hy.symm
  let W := gradientSpace (volume : Measure Space)
  let V := timeSubspace W T
  have hCo (u : TimeL2 T SpatialL2) : κ*‖u‖^2 ≤ ⟪M u,u⟫ := by
    calc
      _ = ∫ t, κ*⟪u t,u t⟫_ℝ ∂timeMeasure T := by
        rw [integral_const_mul,← L2.inner_def,real_inner_self_eq_norm_sq]
      _ ≤ ∫ t, ⟪M u t,u t⟫_ℝ ∂timeMeasure T := by
        apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul κ) (L2.integrable_inner _ _)
        filter_upwards [hM u,hPos] with t hMul hp
        rw [hMul,real_inner_self_eq_norm_sq]
        exact densityOperator_coercive (hρ t) hp (u t)
      _ = _ := by rw [← L2.inner_def]
  obtain ⟨R,hR,hProj,_⟩ := exists_coercive_projectedInverse V M hκ (fun u => hCo u)
  let Q := V.subtypeL.comp (R.comp M)
  refine ⟨Q,?_,?_⟩
  · apply opNorm_le_bound _ (mul_nonneg (inv_nonneg.mpr hκ.le) (norm_nonneg _))
    intro f
    change ‖R (M f)‖ ≤ (κ⁻¹*‖B‖)*‖f‖
    exact ((R.le_of_opNorm_le hR _).trans
      (mul_le_mul_of_nonneg_left (M.le_of_opNorm_le hMNorm _) (inv_nonneg.mpr hκ.le))).trans_eq
        (mul_assoc _ _ _).symm
  · intro f
    have hm : Q f ∈ timeSubspace W T := (R (M f)).property
    have heq : V.starProjection (M (Q f)) = V.starProjection (M f) := hProj (M f)
    have hA (u : TimeL2 T SpatialL2) :
        ∀ᵐ t ∂timeMeasure T, V.starProjection u t = W.starProjection (u t) := by
      rw [← pointwiseTimeProjection_eq_starProjection W]
      exact W.starProjection.coeFn_compLpL u
    filter_upwards [(mem_timeSubspace_iff W (Q f)).mp hm,hA (M (Q f)),hA (M f),hM (Q f),hM f]
      with t ht h₁ h₂ h₃ h₄
    refine ⟨ht,?_⟩
    rw [← h₃,← h₄,← h₁,← h₂,heq]

end ChaplyginBlowup.Acoustic
